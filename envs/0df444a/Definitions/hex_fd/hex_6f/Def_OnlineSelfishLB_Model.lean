-- Prove2me | Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
-- name    : OnlineSelfishLB_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:38.553478+00:00
-- url     : https://prove2.me/theorems/fd6f437d-99f0-5eac-9c8b-f34608017755
-- title:
--   Related machines: loads, completion times, makespan, ℓq norm, OPT and independent rounding
-- statement:
--   Machines are $\mathrm{Fin}\,m$, jobs $\mathrm{Fin}\,n$; speeds $s_i$ and sizes $p_j$ are reals (positivity is a hypothesis of every statement).
--
--   1. **Load and completion time** of an integral assignment $A:\mathrm{Fin}\,n\to\mathrm{Fin}\,m$: $L_i=\sum_{j:A(j)=i}p_j$, $C_i=L_i/s_i$ (p. 4).
--   2. **Fractional allocation**: $x_{ij}\ge0$ with $\sum_i x_{ij}=1$; fractional completion time $\sum_j x_{ij}p_j/s_i$ (p. 4).
--   3. **Objectives**: makespan $\max_i C_i$ ($q=\infty$) and $\|C\|_q=(\sum_i|C_i|^q)^{1/q}$ (pp. 4, 17).
--   4. **OPT**: the least objective over all integral assignments (offline), for the makespan and for $\|\cdot\|_q$.
--   5. **Independent rounding** of $x$ (p. 14): job $j$ goes to machine $i$ with probability $x_{ij}$ independently, so the outcome $\omega$ has probability $\prod_j x_{\omega(j)j}$; probabilities of events and expectations are finite sums.
--
--   **Formalization Note** The makespan is $\sup_i C_i$ over $\mathrm{Fin}\,m$, the maximum when $m\ge1$ (every theorem assumes $0<m$). OPT is an infimum over the finite set of assignments, attained when $m\ge1$.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Section 2, p. 4; p. 14; p. 17

import Mathlib

namespace OnlineSelfishLB

/-!
# Related-machine scheduling: loads, completion times, objectives, OPT, independent rounding

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Section 2, p. 4
(model and fractional relaxation); p. 14 (independent rounding, `OBJ(X)`, `OBJ(Y)`, `OPT`);
Section 5, p. 17 (ℓq norm objective).

**Formalization Note.**
* Machines are `Fin m`, jobs `Fin n` (0-based; the paper's job `j` is `Fin n` index `j - 1`).
  Speeds `s : Fin m → ℝ` and sizes `p : Fin n → ℝ` are real; their positivity (`s i > 0`,
  `p j > 0`, p. 4) is a hypothesis of every statement, not part of these definitions.
* An integral assignment is `A : Fin n → Fin m` (job `j` runs on machine `A j`); the load of
  machine `i` is `L_i = ∑_{j : A j = i} p_j` and its completion time `C_i = L_i / s_i` (p. 4).
* A fractional allocation is a matrix `x : Fin m → Fin n → ℝ` with `x i j ≥ 0` and
  `∑_i x i j = 1` (p. 4); machine `i`'s fractional completion time is `∑_j x_ij p_j / s_i`.
* `makespan C = ⨆ i, C i` is the maximum completion time (`q = ∞`); on `Fin m` with `m ≥ 1`
  this real supremum over a finite nonempty index set is the maximum (for `m = 0` it is `0`;
  every theorem assumes `0 < m`).
* `lqNorm q C = (∑_i |C_i|^q)^{1/q}` (real powers); completion times are nonnegative, so the
  absolute value changes nothing on the instances of the paper.
* `optMakespan s p` / `optLq q s p` is the optimal offline integral objective: the infimum over
  all assignments `Fin n → Fin m`, a finite nonempty set when `m ≥ 1`, so it is attained.
* Independent rounding (p. 14): each job `j` goes to machine `i` with probability `x i j`,
  independently of the other jobs. The outcome `ω : Fin n → Fin m` then has probability
  `∏_j x (ω j) j`; `roundProbEvent` and `roundExpect` are the probability of an event and the
  expectation of a function of the outcome, as finite sums (no measure theory is needed).
-/

open Finset

/-- The load `L_i = ∑_{j : A j = i} p_j` of machine `i` under the integral assignment `A` (p. 4). -/
def load {m n : ℕ} (p : Fin n → ℝ) (A : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j ∈ univ.filter (fun j => A j = i), p j

/-- The completion-time vector `C_i = L_i / s_i` of the integral assignment `A` (p. 4). -/
noncomputable def completion {m n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (A : Fin n → Fin m) :
    Fin m → ℝ :=
  fun i => load p A i / s i

/-- A fractional allocation (p. 4): `x i j ≥ 0` is the fraction of job `j` on machine `i`, and
every job is fully allocated, `∑_i x i j = 1`. -/
def IsFracAlloc {m n : ℕ} (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i, x i j = 1

/-- The completion-time vector of a fractional allocation: `∑_j x_ij p_j / s_i` (p. 4). -/
noncomputable def fracCompletion {m n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (x : Fin m → Fin n → ℝ) : Fin m → ℝ :=
  fun i => (∑ j, x i j * p j) / s i

/-- The makespan `max_i C_i` of a completion-time vector (the objective for `q = ∞`, p. 4). -/
noncomputable def makespan {m : ℕ} (C : Fin m → ℝ) : ℝ :=
  ⨆ i, C i

/-- The ℓq norm `‖C‖_q = (∑_i |C_i|^q)^{1/q}` of a completion-time vector (p. 4, p. 17). -/
noncomputable def lqNorm {m : ℕ} (q : ℝ) (C : Fin m → ℝ) : ℝ :=
  (∑ i, |C i| ^ q) ^ (1 / q)

/-- `OPT` for the makespan: the least makespan of an integral assignment, offline, for speeds `s`
and sizes `p` (p. 14). -/
noncomputable def optMakespan {m n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) : ℝ :=
  ⨅ A : Fin n → Fin m, makespan (completion s p A)

/-- `OPT` for the ℓq norm: the least `‖C‖_q` of an integral assignment, offline (p. 17, p. 26). -/
noncomputable def optLq {m n : ℕ} (q : ℝ) (s : Fin m → ℝ) (p : Fin n → ℝ) : ℝ :=
  ⨅ A : Fin n → Fin m, lqNorm q (completion s p A)

/-- Independent rounding of the fractional allocation `x` (p. 14): the probability of the
outcome `ω` (job `j` placed on machine `ω j`, independently across jobs) is `∏_j x (ω j) j`. -/
def roundProb {m n : ℕ} (x : Fin m → Fin n → ℝ) (ω : Fin n → Fin m) : ℝ :=
  ∏ j, x (ω j) j

open Classical in
/-- The probability that the independent rounding of `x` produces an outcome in the event `E`. -/
noncomputable def roundProbEvent {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (E : (Fin n → Fin m) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter E, roundProb x ω

/-- The expectation of `f` (a function of the outcome) under the independent rounding of `x`. -/
noncomputable def roundExpect {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (f : (Fin n → Fin m) → ℝ) : ℝ :=
  ∑ ω, roundProb x ω * f ω

end OnlineSelfishLB


