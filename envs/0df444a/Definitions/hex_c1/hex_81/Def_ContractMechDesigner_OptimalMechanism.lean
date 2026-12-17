-- Prove2me | Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
-- name    : ContractMechDesigner_OptimalMechanism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:37.557493+00:00
-- url     : https://prove2.me/theorems/c181e32f-669e-5c43-9b46-01d540c5a925
-- title:
--   Definition C.1, Proposition 3.2, eq. (2) — the virtual welfare maximizer $M^\star_t$, the principal's payoff $U(t)$ and $U^*$
-- statement:
--   **Virtual welfare maximizer** (Definition C.1) on values $v_i\sim F_i$: buyer $i$ wins iff her virtual value $\phi_i(v_i)$ is real, non-negative, maximal among the buyers with real virtual values, and strictly larger than that of every lower-indexed buyer (ties to the lowest index; the page leaves the tie-break open). The winner pays her **threshold value**, the infimum of the values with which she would still win.
--
--   $M^\star_t$ (Proposition 3.2) runs this on the contracted contributions $w_{t,i}=\langle t,\gamma_i\rangle-c_i$ with laws $F_{t,i}$ and pays the winner $\langle t,\gamma_i\rangle$ minus her threshold contracted contribution.
--
--   $U(t)=\sum_i\langle1-t,\gamma_i\rangle\Pr_c[i\text{ wins }M^\star_t(c)]$ (eq. (2)) is the principal's subgame-perfect payoff under $t$, and $U^*=\sup_{t\in\mathbb R^m_+}U(t)$.
--
--   **Formalization Note.** The page's payment $\langle t,\gamma_i\rangle-\phi_{t,i}^{-1}(\max_{j\ne i}(\phi_{t,j})^+)$ with $\phi^{-1}(p)=\max\{z\ge0:\phi(z)\le p\}$ equals the threshold when the virtual values are strictly increasing; for a flat $\phi$ it is unattained or exceeds the winner's value. The threshold payment is the DSIC, IR one (`DISPROOF.md`).
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Definition C.1, pp. 30–31 (PDF 31–32); Proposition 3.2, p. 16 (PDF 17); eq. (2), p. 34 (PDF 35)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-!
# The virtual welfare maximizer and the principal's equilibrium payoff

Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Definition C.1, pp. 30–31 (PDF 31–32); Proposition 3.2, p. 16 (PDF 17); eq. (2), p. 34 (PDF 35).

**Formalization Note.**
* `vwmWins laws v i` is the allocation of the virtual welfare maximizer (Definition C.1) on the value
  profile `v`, values `v_j ∼ laws j`: buyer `i` wins iff her virtual value is a real number
  (`v i ∈ vvDomain`), is non-negative, is maximal among the buyers whose virtual value is a real
  number, and is strictly larger than that of every lower-indexed buyer. The paper leaves the
  tie-break among equal maximal virtual values open ("assign the task to the agent with the maximum
  virtual value"); the lowest index wins. A buyer whose virtual value is `−∞` (outside `vvDomain`:
  the bottom of the support when the density vanishes there, or a value outside the support) never
  wins. A virtual value of exactly `0` wins, as printed ("if the virtual values are all negative, no
  agent is assigned the task; otherwise ...").
* Payments are threshold payments: the winner pays `vwmCritical laws v i`, the infimum of the
  values at which she would still win against `v_{-i}`. The paper prints
  `ϕ_i^{-1}(max_{j≠i} (ϕ_j(v_j))^+)` with `ϕ^{-1}(p) = max{z ≥ 0 : ϕ(z) ≤ p}` (footnote 13). The two
  agree when the virtual values are strictly increasing; when `ϕ_i` is constant on an interval (the
  truncated equal-revenue law of Definition C.3 has `ϕ ≡ 0` on `[R*, w̄)`) the printed maximum is not
  attained or exceeds the winner's value, and the mechanism would not be ex-post IR. The threshold
  payment is the one that makes the allocation DSIC and IR (see `DISPROOF.md` of the mission).
* `optMech I t` is the intermediary's mechanism `M*_t` of Proposition 3.2: the virtual welfare
  maximizer for the contracted contributions `w_{t,i} = ⟨t, γ_i⟩ − c_i` with laws `F_{t,i}`, paying
  agent `i` the amount `⟨t, γ_i⟩ − (threshold value)` when she wins.
* `principalUtility I t` is eq. (2): `Σ_i ⟨1 − t, γ_i⟩ Pr_c[i wins M*_t(c)]`, the principal's payoff in
  the subgame-perfect equilibrium in which the intermediary answers `t` with `M*_t`.
  `optimalPayoff I` is its supremum `U*` over contracts `t ∈ ℝ^m_+` (bounded by `max_i r_i`).
-/

noncomputable section

variable {n m : ℕ}

/-- Definition C.1, allocation: buyer `i` is the winner of the virtual welfare maximizer at `v`
(non-negative maximal virtual value, ties to the lowest index). -/
def vwmWins (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  v i ∈ vvDomain (laws i) ∧ 0 ≤ virtualValue (laws i) (v i) ∧
    (∀ j, v j ∈ vvDomain (laws j) → virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)) ∧
    (∀ j, j < i → v j ∈ vvDomain (laws j) →
      virtualValue (laws j) (v j) < virtualValue (laws i) (v i))

/-- Definition C.1, allocation probabilities `x†(v)` (`1` for the winner, `0` otherwise). -/
def vwmAlloc (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical exact if vwmWins laws v i then 1 else 0

/-- The threshold value of buyer `i` against `v_{-i}`: the infimum of the values with which she
would win. -/
def vwmCritical (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  sInf {u | vwmWins laws (Function.update v i u) i}

/-- The virtual welfare maximizer auction of Definition C.1 (buyers pay the seller their threshold
value when they win). -/
def vwmAuction (laws : Fin n → Measure ℝ) : Mechanism n where
  x := vwmAlloc laws
  p := fun v i => vwmCritical laws v i * vwmAlloc laws v i

/-- The contracted contribution profile `w_t = (⟨t, γ_i⟩ − c_i)_i` of a cost profile `c`. -/
def contractedProfile (I : Instance n m) (t : Fin m → ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => payment I t i - c i

/-- The intermediary's mechanism `M*_t = (x*_t, p*_t)` of Proposition 3.2 on reported costs:
the virtual welfare maximizer on the contracted contributions, paying the winner
`⟨t, γ_i⟩ − (threshold contracted contribution)`. -/
def optMech (I : Instance n m) (t : Fin m → ℝ) : Mechanism n where
  x := fun c => vwmAlloc (contractedLaw I t) (contractedProfile I t c)
  p := fun c i =>
    (payment I t i - vwmCritical (contractedLaw I t) (contractedProfile I t c) i) *
      vwmAlloc (contractedLaw I t) (contractedProfile I t c) i

/-- The principal's equilibrium utility `U(t)` under contract `t` (eq. (2), p. 34). -/
def principalUtility (I : Instance n m) (t : Fin m → ℝ) : ℝ :=
  principalUtilityOf I t (optMech I t)

/-- The principal's optimal utility `U* = sup_{t ∈ ℝ^m_+} U(t)`. -/
def optimalPayoff (I : Instance n m) : ℝ :=
  sSup (principalUtility I '' {t | IsContract t})

end

end ContractMechDesigner


