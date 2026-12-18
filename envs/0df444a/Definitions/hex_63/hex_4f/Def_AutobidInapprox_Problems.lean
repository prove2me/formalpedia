-- Prove2me | Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems
-- name    : AutobidInapprox_Problems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:22.798973+00:00
-- url     : https://prove2.me/theorems/634f2c98-2a5b-5bae-8918-68867a6df11f
-- title:
--   Encoded instances and hardness of approximating the best autobidding equilibrium
-- statement:
--   A code is $(n,k,M,v,\mathrm{sig})$ with $M\in\mathbb Q$, $v,\mathrm{sig}:[n]\times[k]\to\mathbb Q$, encoded in binary; its instance has autobidders $[n]$, items $[k]$, no item reserves and signals $\mathrm{sig}$. It is *valid* if $n\ge1$, $M\ge1$, $v\ge0$ and $\mathrm{sig}=0$ (a plain instance), and *$\gamma$-valid* if $n\ge1$, $M\ge1$, $v\ge0$ and $\gamma v\le\mathrm{sig}\le v$.
--
--   **EqApproxHard**(valid, objective, $\rho$): there is $s>0$ such that the promise problem YES = {valid codes having an autobidding equilibrium with objective $\ge\max(1,\rho(c))\,s$}, NO = {valid codes all of whose autobidding equilibria have objective $<s$} is NP-hard. This is the gap problem behind "NP-hard to compute an autobidding equilibrium that approximates the optimal (best-equilibrium) objective within $\rho$": such an algorithm would decide it. The optimum is over autobidding equilibria, not over all allocations.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Section 2, (3), pp. 9-10 (PDF 11-12); Theorems 3.10-3.19, pp. 15-18 (PDF 17-20)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_83.hex_a6.Def_AutobidInapprox_Complexity

noncomputable section
open Classical

namespace AutobidInapprox

/-- A finite, encoded autobidding instance with rational data (arXiv:2602.09110v1, Section 2,
p. 7: `N = [n]`, `S = [k]`, values `v_{ij}`, multiplier bound `M`), together with signals
`sig_{ij}` (Definition 3.16), which are all `0` for the problems of Sections 3.3 and 4. -/
structure Code where
  n : ℕ
  k : ℕ
  M : ℚ
  val : Fin n → Fin k → ℚ
  sig : Fin n → Fin k → ℚ

namespace Code

/-- Binary encoding of a code: `n`, `k`, `M`, then the `n·k` values and the `n·k` signals row by
row (uniquely decodable). -/
def enc (c : Code) : List Bool :=
  encNat c.n ++ encNat c.k ++ encRat c.M ++
    (List.finRange c.n).flatMap (fun i => (List.finRange c.k).flatMap (fun j => encRat (c.val i j))) ++
    (List.finRange c.n).flatMap (fun i => (List.finRange c.k).flatMap (fun j => encRat (c.sig i j)))

/-- The autobidding instance described by a code: autobidders `Fin n`, items `Fin k`, no item
reserve prices, and the signals `sig` used as reserve prices. -/
def inst (c : Code) : Instance (Fin c.n) (Fin c.k) :=
  { val := fun i j => (c.val i j : ℝ)
    M := (c.M : ℝ)
    reserve := fun _ => 0
    signal := fun i j => (c.sig i j : ℝ) }

/-- A valid plain instance (Section 2): at least one autobidder, `M ≥ 1`, nonnegative values, and no
signals (so no reserve prices at all). -/
def Valid (c : Code) : Prop :=
  1 ≤ c.n ∧ 1 ≤ c.M ∧ (∀ i j, 0 ≤ c.val i j) ∧ ∀ i j, c.sig i j = 0

/-- A valid instance with reserve prices set to `γ`-approximate signals (Definition 3.16, p. 17):
at least one autobidder, `M ≥ 1`, nonnegative values and `sig_{ij} ∈ [γ v_{ij}, v_{ij}]`. -/
def ValidSig (γ : ℝ) (c : Code) : Prop :=
  1 ≤ c.n ∧ 1 ≤ c.M ∧ (∀ i j, 0 ≤ c.val i j) ∧
    ∀ i j, γ * (c.val i j : ℝ) ≤ (c.sig i j : ℝ) ∧ (c.sig i j : ℝ) ≤ (c.val i j : ℝ)

end Code

/-- The two objectives of Section 2 (p. 7): welfare and revenue. -/
inductive Objective
  | welfare
  | revenue

/-- The value of an objective at `(m, x)`. -/
def Objective.eval {N S : Type} [Fintype N] [Fintype S] : Objective → Instance N S → (N → ℝ) →
    (N → S → ℝ) → ℝ
  | .welfare, I, _, x => I.welfare x
  | .revenue, I, m, x => I.revenue m x

/-- **"It is NP-hard to compute an autobidding equilibrium that approximates the optimal one within
a factor `ρ`"** (arXiv:2602.09110v1, (3) on p. 9 and Theorems 3.10-3.19), for the instances
`valid` and the objective `obj`; the factor `ρ c` may depend on the instance. Read as the gap
problem the paper's reductions produce: there is a threshold `s > 0` such that it is NP-hard to
distinguish instances having an autobidding equilibrium with objective at least `max(1, ρ)·s`
from instances all of whose autobidding equilibria have objective below `s`. An algorithm that
returns an equilibrium with objective at least `OPT/ρ` (OPT the best equilibrium) would decide this
problem. A factor `ρ ≤ 1` is read as `1`, i.e. as hardness of the optimum itself. -/
def EqApproxHard (valid : Code → Prop) (obj : Objective) (ρ : Code → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ PromiseNPHard
    {w | ∃ c : Code, valid c ∧ w = c.enc ∧
      ∃ m x, c.inst.IsEquilibrium m x ∧ max 1 (ρ c) * s ≤ obj.eval c.inst m x}
    {w | ∃ c : Code, valid c ∧ w = c.enc ∧
      ∀ m x, c.inst.IsEquilibrium m x → obj.eval c.inst m x < s}

end AutobidInapprox


