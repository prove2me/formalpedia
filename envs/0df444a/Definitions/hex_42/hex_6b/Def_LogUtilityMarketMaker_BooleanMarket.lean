-- Prove2me | Definitions.hex_42.hex_6b.Def_LogUtilityMarketMaker_BooleanMarket
-- name    : LogUtilityMarketMaker_BooleanMarket
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:02.034931+00:00
-- url     : https://prove2.me/theorems/426bf446-f9d3-53ca-ad5b-5086e8e87fc3
-- title:
--   Boolean betting market: two-clause securities on distinct events, the induced state and the solution set
-- statement:
--   There are $n$ binary events $A_1,\dots,A_n$; an outcome is an assignment $\omega:\{1..n\}\to\{\text{true},\text{false}\}$, so there are $N=2^n$ outcomes. A security $F$ is a disjunction of two literals on distinct events, $A_{i_1}\vee A_{i_2}$, $\bar A_{i_1}\vee A_{i_2}$, $A_{i_1}\vee\bar A_{i_2}$ or $\bar A_{i_1}\vee\bar A_{i_2}$ with $i_1\neq i_2$; it is encoded by two (event, truth value) literals, and $\omega\models F$ when $\omega$ makes one of the literals true. If $k$ securities $F_1,\dots,F_k$ are each bought in the same quantity $q$, the market state pays
--   $$q_\omega=q\cdot|\{i:\omega\models F_i\}|$$
--   on outcome $\omega$. $M$ is the set of solutions of $F=F_1\wedge\dots\wedge F_k$.
--
--   **Algorithm 1** (the reduction from #2-SAT): with $q=C_0(2^n-1)$, if $F$ has a solution, pick one, $\omega$, and return $\lfloor 1/p_\omega\rfloor$, where $p_\omega$ is the CLUM price of the indicator security of $\omega$ at the state $q_\omega$ above; if $F$ has no solution, return $0$.
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, §2.1–2.2 (PDF pp. 3–4)

import Mathlib
import Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM

namespace LogUtilityMarketMaker

open Finset

/-! # The Boolean betting market of Section 2

arXiv:2510.12952v1, §2.1–2.2 (PDF pp. 3–4). There are `n` binary events `A₁, …, Aₙ`; an outcome
is an assignment `ω : Fin n → Bool` (`N = 2ⁿ` outcomes). A security is a disjunction of two
literals on distinct events: `A_{i₁} ∨ A_{i₂}`, `Ā_{i₁} ∨ A_{i₂}`, `A_{i₁} ∨ Ā_{i₂}` or
`Ā_{i₁} ∨ Ā_{i₂}`, `i₁ ≠ i₂`. `k` securities `F₁, …, F_k` are each bought in the same quantity `q`,
so the market state pays `q · #{i : ω ⊨ F_i}` on outcome `ω`. -/

/-- A two-clause security `ℓ₁ ∨ ℓ₂` on distinct events; the literal `(i, s)` is "`A_i` has truth
value `s`" (`s = true`: `A_i`; `s = false`: `Ā_i`). -/
structure TwoClause (n : ℕ) where
  i₁ : Fin n
  s₁ : Bool
  i₂ : Fin n
  s₂ : Bool
  distinct : i₁ ≠ i₂

/-- `ω ⊨ F`: the outcome `ω` makes the clause true. -/
def TwoClause.Sat {n : ℕ} (F : TwoClause n) (ω : Fin n → Bool) : Prop :=
  ω F.i₁ = F.s₁ ∨ ω F.i₂ = F.s₂

instance {n : ℕ} (F : TwoClause n) (ω : Fin n → Bool) : Decidable (F.Sat ω) := by
  unfold TwoClause.Sat; infer_instance

/-- `#{i : ω ⊨ F_i}`. -/
def numSatisfied {n k : ℕ} (F : Fin k → TwoClause n) (ω : Fin n → Bool) : ℕ :=
  (univ.filter (fun i => (F i).Sat ω)).card

/-- The market state after each `F_i` is bought in quantity `qty`: `q_ω = qty · #{i : ω ⊨ F_i}`. -/
def boolState {n k : ℕ} (F : Fin k → TwoClause n) (qty : ℝ) : (Fin n → Bool) → ℝ :=
  fun ω => qty * (numSatisfied F ω : ℝ)

/-- `M`, the set of solutions (satisfying assignments) of `F = F₁ ∧ ⋯ ∧ F_k`. -/
def solutions {n k : ℕ} (F : Fin k → TwoClause n) : Finset (Fin n → Bool) :=
  univ.filter (fun ω => ∀ i, (F i).Sat ω)

/-- The quantity in which each security is bought in the reduction: `q = C₀(2ⁿ − 1)`
(§2.2, PDF p. 4). -/
noncomputable def reductionQty (C0 : ℝ) (n : ℕ) : ℝ := C0 * ((2 : ℝ) ^ n - 1)

open Classical in
/-- **Algorithm 1** (Reduce #2-SAT → CLUM, §2.2, PDF p. 3): if `F = F₁ ∧ ⋯ ∧ F_k` has a solution,
take one, `ω`, price its indicator security at the state reached when every `F_i` is bought in
quantity `C₀(2ⁿ − 1)`, and return `⌊1/p_ω⌋`; if `F` has no solution, return `0`. -/
noncomputable def alg1Output {n k : ℕ} (C0 : ℝ) (F : Fin k → TwoClause n) : ℤ :=
  if h : ∃ ω, ∀ i, (F i).Sat ω then
    ⌊1 / outcomePrice C0 (boolState F (reductionQty C0 n)) h.choose⌋
  else 0

end LogUtilityMarketMaker


