-- Prove2me | Definitions.hex_9d.hex_97.Def_AuctionsExperiments_Interdep
-- name    : AuctionsExperiments_Interdep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:56.130347+00:00
-- url     : https://prove2.me/theorems/9d973031-7683-570c-a2eb-9a4a196702a3
-- title:
--   Section 5.1, p. 24 — interdependent valuations and their symmetric monotone equilibria
-- statement:
--   An interdependent valuation $u(v_i,v_{-i})$ (own type first): $u:\mathbb R_+\times\mathbb R_+^{n-1}\to\mathbb R_+$ continuous, strictly increasing in the own type, increasing and symmetric in the other types; bidder $i$'s value at the type profile $w$ is $u(w_i,w_{-i})$. Types are i.i.d. $F_\theta$ given $\theta$ and every buyer observes her type and $\theta$; a symmetric monotone equilibrium is defined as in Section 2 with this valuation.
-- source:
--   arXiv:2609.21168v1, Section 5.1, p. 24

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Interdependent values (Section 5.1, p. 24, of arXiv:2609.21168v1). -/

/-- An interdependent valuation (p. 24): `u w` is the value of a bidder whose own type is `w 0`
when the other bidders' types are `w 1, …, w (n-1)`, i.e. the paper's `u(v_i, v_{-i})`;
`u : ℝ_+ × ℝ_+^{n-1} → ℝ_+` is continuous, strictly increasing in the own type, increasing in and
symmetric in the other types. -/
structure Valuation (n : ℕ) [NeZero n] where
  /-- `u (v_i, v_{-i})`, own type at coordinate `0` -/
  u : (Fin n → ℝ) → ℝ
  continuousOn : ContinuousOn u (Set.pi univ fun _ => Ici 0)
  nonneg : ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → 0 ≤ u w
  strictMono_own : ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → ∀ t : ℝ, w 0 < t →
    u w < u (Function.update w 0 t)
  mono_others : ∀ w w' : Fin n → ℝ, (∀ j, 0 ≤ w j) → w 0 = w' 0 → w ≤ w' → u w ≤ u w'
  symm_others : ∀ (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), σ 0 = 0 → u (w ∘ σ) = u w

/-- Bidder `i`'s value at the type profile `w`: `u(w_i, w_{-i})`. -/
def Valuation.val {n : ℕ} [NeZero n] (U : Valuation n) : Fin n → (Fin n → ℝ) → ℝ :=
  fun i w => U.u (w ∘ Equiv.swap 0 i)

/-- A symmetric (strictly) monotone equilibrium `(β θ)` of the standard auction `ψ` with
interdependent valuation `U` (p. 24): types are i.i.d. `F_θ` given `θ`, every buyer observes her
type and `θ`, and at each `θ ∈ Θ` the bidding function `β θ` is a symmetric monotone equilibrium. -/
def IsSymMonoEqInter (E : ValueFamily) (n : ℕ) [NeZero n] (U : Valuation n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, IsSymMonoEqAt (standardMech ψ tb 1) U.val
    (fun i v => iidGiven (E.valueLaw θ) i v) (E.I θ) (β θ)

end AuctionsExperiments


