-- Prove2me | Definitions.hex_fb.hex_91.Def_EthierKurtz_twoTypeKurtzPath
-- name    : EthierKurtz_twoTypeKurtzPath
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T11:37:34.681924+00:00
-- url     : https://prove2.me/theorems/fb910bdc-a24e-4e1d-b46d-9dc902ec1603
-- title:
--   Random-time-change construction of a two-type branching path
-- statement:
--   Fix an initial population $z_0\in\mathbb N^2$, rates $\lambda_0,\lambda_1$, and for each type $r\in\{0,1\}$ a sequence of gaps $g_{r,0},g_{r,1},\dots$ and of offspring vectors $k_{r,0},k_{r,1},\dots\in\mathbb N^2$. Let $C_r$ be the compound counting path in "internal time" whose $j$-th jump occurs at internal time $g_{r,0}+\dots+g_{r,j-1}$ and has size $k_{r,j-1}-e_r$. The definition produces, event by event, the path of the random-time-change (Kurtz) representation
--
--   $$
--   Z(t)=z_0+\sum_{r=0}^{1}C_r\Big(\lambda_r\int_0^t Z_r(s)\,ds\Big).
--   $$
--
--   Concretely, a state records the current time, the population, the number of events of each type and the residual internal time of each type until its next arrival. Type $r$ consumes internal time at rate $\lambda_r Z_r$; the type whose residual is exhausted first fires (ties go to type $0$): one individual of that type is replaced by its next offspring vector, its next gap is drawn, and the other type's residual is reduced by the internal time it consumed. If no type has positive rate, no further event occurs.
--
--   The path at time $t$ is the population after the last event at or before $t$. If the event times stay bounded (explosion), the path is defined to be constantly $z_0$; with independent unit-exponential gaps and offspring laws with finite mean this happens with probability zero.
--
--   This is the standard way to realize two-type Markov branching processes from i.i.d. driving data, and it is the bridge between functional limit theorems for random walks and diffusion limits of branching processes.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Ch. 9 §2 Thm 2.1 (pp. 392–393); random-time-change representation of Markov chains in Z^d as in Ch. 6 §4 (Kurtz representation X(t)=X(0)+Σ_l l·Y_l(∫β_l(X))). https://doi.org/10.1002/9780470316658

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace EthierKurtz

/-- State of the two-type random-time-change (Kurtz) construction after a number of events:
the event time (`⊤` once no further event can occur), the population, the number of events of
each type so far, and the residual internal clock of each type until its next arrival. -/
structure TwoTypeKurtzState where
  time : ℝ≥0∞
  pop : ℕ × ℕ
  cnt : Fin 2 → ℕ
  resid : Fin 2 → ℝ

/-- Population of type `r` as a real number. -/
def twoTypeKurtzCoord (p : ℕ × ℕ) (r : Fin 2) : ℝ :=
  if r = 0 then (p.1 : ℝ) else (p.2 : ℝ)

/-- One event of the construction. Type `r` consumes internal time at rate `rate r * pop_r`;
the type whose residual internal clock is exhausted first fires (ties go to type `0`), is
replaced by its next offspring vector `k r (cnt r)`, and draws its next gap `g r (cnt r + 1)`;
the other type's residual clock is reduced by the internal time it consumed. With no positive
rate the state is frozen at time `⊤`. -/
noncomputable def twoTypeKurtzStep (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ)
    (k : Fin 2 → ℕ → ℕ × ℕ) (s : TwoTypeKurtzState) : TwoTypeKurtzState :=
  let lam := fun r : Fin 2 => rate r * twoTypeKurtzCoord s.pop r
  let hold := fun r : Fin 2 => if 0 < lam r then ENNReal.ofReal (s.resid r / lam r) else ⊤
  if hold 0 = ⊤ ∧ hold 1 = ⊤ then { s with time := ⊤ }
  else
    let w : Fin 2 := if hold 0 ≤ hold 1 then 0 else 1
    let Δ : ℝ := (hold w).toReal
    let off := k w (s.cnt w)
    { time := s.time + hold w
      pop := if w = 0 then (s.pop.1 - 1 + off.1, s.pop.2 + off.2)
        else (s.pop.1 + off.1, s.pop.2 - 1 + off.2)
      cnt := fun r => if r = w then s.cnt r + 1 else s.cnt r
      resid := fun r => if r = w then g r (s.cnt r + 1) else s.resid r - lam r * Δ }

/-- The states of the construction, started from population `z₀` at time `0`. -/
noncomputable def twoTypeKurtzState (z₀ : ℕ × ℕ) (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ)
    (k : Fin 2 → ℕ → ℕ × ℕ) : ℕ → TwoTypeKurtzState
  | 0 => { time := 0, pop := z₀, cnt := fun _ => 0, resid := fun r => g r 0 }
  | j + 1 => twoTypeKurtzStep rate g k (twoTypeKurtzState z₀ rate g k j)

open Classical in
/-- The two-type branching path produced by the random time change
`Z(t) = z₀ + Σ_r C_r(rate_r ∫₀ᵗ Z_r)`, where `C_r` is the compound Poisson process with
unit-rate gaps `g r ·` and replacement vectors `k r · - e_r`: the population after the last
event at or before `t`. If the event times stay bounded (explosion), the path is defined to be
constantly `z₀`. -/
noncomputable def twoTypeKurtzPath (z₀ : ℕ × ℕ) (rate : Fin 2 → ℝ) (g : Fin 2 → ℕ → ℝ)
    (k : Fin 2 → ℕ → ℕ × ℕ) (t : ℝ≥0) : ℕ × ℕ :=
  if h : ∀ u : ℝ≥0, ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState z₀ rate g k j).time then
    (twoTypeKurtzState z₀ rate g k (Nat.find (h t) - 1)).pop
  else z₀

end EthierKurtz


