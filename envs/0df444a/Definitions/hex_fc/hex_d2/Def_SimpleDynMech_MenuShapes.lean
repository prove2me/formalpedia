-- Prove2me | Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes
-- name    : SimpleDynMech_MenuShapes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:51:26.271688+00:00
-- url     : https://prove2.me/theorems/fcd27fbd-6eed-5942-a52e-654b18840666
-- title:
--   Price-and-lottery and dynamic posted-price mechanisms
-- statement:
--   A menu option $(\rho,\pi)$ serves a buyer now with probability $\rho$ at expected payment $\pi$; a type-$v$ buyer present in period $t$ who takes it gets $\delta_t v\rho-\pi+(1-\rho)U_{t+1}(v)$ (waiting is $(0,0)$). $M$ is a **price-and-lottery mechanism** if in every period $t$ there are a price $p_t$, a lottery price $\bar p_t<p_t$ paid only by the winners (Section 5 (ii), p. 22; Examples 2 and 3), and a winning probability $\rho_t\in[0,1]$, so that a lottery entrant's expected payment is $\rho_t\bar p_t$ (the proof's $p^\ell_t$ on p. 18), such that every type $v\in[0,1]$ is assigned one of $(0,0)$, $(\rho_t,\rho_t\bar p_t)$, $(1,p_t)$ and the assigned option is a best one of the three for that type; the lottery quantity is $c_t=\rho_t\int_{[0,1]}\mathbf 1\{v\text{ enters the lottery}\}f^*_t\,d\mu$ (winning probability times demand). $M$ is a **dynamic posted-price mechanism** if in every period there is one price $p_t$ with every type assigned a best one of $(0,0)$, $(1,p_t)$.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Theorems 1 and 2, p. 3; proof pp. 17–18; Section 5 (ii), p. 22

import Mathlib
import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue

namespace SimpleDynMech

/-!
# Price-and-lottery and dynamic posted-price mechanisms

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Theorem 1 and Theorem 2 (p. 3) and their proof (pp. 17–18).

**Formalization Note.**
* A menu option is a pair `(ρ, π)`: served now with probability `ρ` at expected payment `π`.
  `menuPayoff M t v ρ π = δ_t v ρ − π + (1 − ρ) U_{t+1}(v)` is the payoff of a type-`v` buyer
  present in period `t` who takes it (waiting is `(0, 0)`).
* **Price and lottery** in period `t` (Theorem 1): the seller offers the good at the price `ph`
  (option `(1, ph)`) and a quantity `c` of the good in a lottery at the price `pl < ph`; a lottery
  entrant wins with probability `ρ ∈ [0,1]` and pays the lottery price `pl` only if he wins
  (Section 5 (ii), p. 22: a payment is made exactly when the buyer gets the item; Examples 2 and 3,
  pp. 4–6: "`c_i` copies of the good offered for a price of `p_i`", only the winners pay). So the
  lottery option is `(ρ, ρ · pl)` (expected payment `ρ · pl`, the proof's `p^ℓ_t`, p. 18), and the
  per-unit lottery price `pl` is compared with `ph`. The direct mechanism takes, at every
  `v ∈ [0,1]`, one of the three options `(0,0)`, `(ρ, ρ · pl)`, `(1, ph)`, and the option it assigns
  is a best one of the three for that type (the menu is really offered: no type prefers an option
  it is not given). The quantity is `c = ρ · ∫_{[0,1]} 1{v takes the lottery} f*_t dμ` (winning
  probability times demand; the proof's displayed `I^ℓ_t` on p. 18 divides by `r^ℓ_t`, a typo, see
  `lotteryQuantity`). Degenerate periods (`ρ = 0`, `c = 0`, or no type buying at `ph`) are
  allowed, as in the proof (p. 18).
* **Dynamic posted price** in period `t` (Theorem 2): one price `pt`; the direct mechanism takes
  one of the options `(0,0)`, `(1, pt)` at every `v ∈ [0,1]`, and the assigned option is a best
  one of the two. -/

open MeasureTheory Set

/-- Payoff of a type-`v` buyer present in period `t` who takes the menu option "served now with
probability `ρ` at expected payment `π`": `δ_t v ρ − π + (1 − ρ) U_{t+1}(v)`. -/
noncomputable def menuPayoff {m : Market} (M : Mechanism m) (t : ℕ) (v ρ π : ℝ) : ℝ :=
  m.δ t * v * ρ - π + (1 - ρ) * utility M (t + 1) v

/-- The quantity `c_t` of the good offered in the period-`t` lottery with winning probability `ρ`
and lottery price `pl` (paid by a winner, so an entrant's expected payment is `ρ · pl`): `ρ` times
the mass of present buyers who enter the lottery (p. 18, with the division by `r^ℓ_t` of the printed `I^ℓ_t` corrected to a
multiplication). -/
noncomputable def lotteryQuantity {m : Market} (M : Mechanism m) (t : ℕ) (ρ pl : ℝ) : ℝ :=
  ρ * ∫ v in Icc (0 : ℝ) 1,
    Set.indicator {u | M.r t u = ρ ∧ M.p t u = ρ * pl} (presentDensity M t) v ∂m.μ

/-- `M` is a **price-and-lottery mechanism** (Theorem 1, p. 3): in every period `t < T` the seller
offers the good at a price `ph` and a quantity `c` of it in a lottery at a price `pl < ph`, paid by
the winners of the lottery. -/
def IsPriceLotteryMech {m : Market} (M : Mechanism m) : Prop :=
  ∀ t < m.T, ∃ ph pl ρ c : ℝ, pl < ph ∧ ρ ∈ Icc (0 : ℝ) 1 ∧ c = lotteryQuantity M t ρ pl ∧
    ∀ v ∈ Icc (0 : ℝ) 1,
      ((M.r t v = 0 ∧ M.p t v = 0) ∨ (M.r t v = ρ ∧ M.p t v = ρ * pl) ∨
          (M.r t v = 1 ∧ M.p t v = ph)) ∧
        menuPayoff M t v 0 0 ≤ menuPayoff M t v (M.r t v) (M.p t v) ∧
        menuPayoff M t v ρ (ρ * pl) ≤ menuPayoff M t v (M.r t v) (M.p t v) ∧
        menuPayoff M t v 1 ph ≤ menuPayoff M t v (M.r t v) (M.p t v)

/-- `M` is a **dynamic posted-price mechanism** (Theorem 2, p. 3): in every period `t < T` the
seller offers the good at one price `pt`. -/
def IsPostedPriceMech {m : Market} (M : Mechanism m) : Prop :=
  ∀ t < m.T, ∃ pt : ℝ, ∀ v ∈ Icc (0 : ℝ) 1,
    ((M.r t v = 0 ∧ M.p t v = 0) ∨ (M.r t v = 1 ∧ M.p t v = pt)) ∧
      menuPayoff M t v 0 0 ≤ menuPayoff M t v (M.r t v) (M.p t v) ∧
      menuPayoff M t v 1 pt ≤ menuPayoff M t v (M.r t v) (M.p t v)

end SimpleDynMech


