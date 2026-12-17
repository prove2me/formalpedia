-- Prove2me | Definitions.hex_e7.hex_d9.Def_StationaryBipMatching_RealRAM
-- name    : StationaryBipMatching_RealRAM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:36.055593+00:00
-- url     : https://prove2.me/theorems/e7d905c1-acfa-5f5c-aba4-02ae775b4d9e
-- title:
--   Real-RAM with exp and a separation-based convex optimisation oracle
-- statement:
--   The computation model for "polynomial time". A program is a main code and a separation routine over natural and real registers, with exact real arithmetic, $\exp$, comparisons, indirect addressing and jumps, and one oracle instruction: maximise a linear objective over the set $K$ of points accepted by the separation routine. The call is allowed only if the routine, started from the current state with the query point in memory, halts within the separation budget on every point and outputs, for every rejected point, a hyperplane strictly separating it from $K$ (so $K$ is closed and convex); the oracle then returns a maximiser whenever one exists, and is otherwise unconstrained. Every main step, including an oracle call, costs one unit, and every run of the separation routine is bounded by the same budget. This is the Grötschel–Lovász–Schrijver oracle model the paper uses in Claim 2.2 (Appendix C.2) to solve (TLPon), whose constraints have $\exp$ coefficients and are $2^{|I|}$ in number.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Theorem 1.1 p. 3; Claim 2.2 p. 5 and its proof, Appendix C.2, p. 30

import Mathlib

/-!
# A real-RAM with `exp` and a separation-based convex optimisation oracle

The computation model behind "polynomial-time" in AmaniHamedani, Aouad, Pollner and Saberi,
arXiv:2411.08218v1 (Theorem 1.1, p. 3; Claim 2.2, p. 5; Proposition 3.7, p. 12; Theorem 4.1,
p. 25). The paper's LP (TLPon) has coefficients `1 − exp(−Σ_{i∈H} λ_i/μ_i)` and `2^|I|`
constraints; its Claim 2.2 (proof, Appendix C.2, p. 30) solves it through a polynomial-time
separation oracle, i.e. in the Grötschel–Lovász–Schrijver oracle model.

The model below is a register machine over natural and real registers, with exact real
arithmetic, `exp`, comparisons, indirect addressing, and one oracle instruction `convexOpt`. A
program has a main code and a *separation routine*. `convexOpt` maximises a linear objective over
the set `K` of points the separation routine accepts. The call is only allowed (otherwise the run
fails) when the separation routine, started from the current machine state with the query point
written into memory, halts within the separation budget on *every* point and, on every point it
rejects, outputs a hyperplane strictly separating that point from `K`. Such a `K` is closed and
convex. The oracle returns an optimal point whenever an optimum exists. Each main-code step,
including an oracle call, costs one unit; every run of the separation routine is bounded by the
same budget. There is no instruction that evaluates an arbitrary function.
-/

namespace StationaryBipMatching

/-- Instructions of the real-RAM. -/
inductive Instr where
  | natConst (dst value : ℕ)
  | realConst (dst : ℕ) (value : ℚ)
  | natCopy (dst src : ℕ)
  | realCopy (dst src : ℕ)
  | natAdd (dst lhs rhs : ℕ)
  | natSub (dst lhs rhs : ℕ)
  | natMul (dst lhs rhs : ℕ)
  | natLoad (dst addressRegister : ℕ)
  | natStore (addressRegister src : ℕ)
  | realAdd (dst lhs rhs : ℕ)
  | realSub (dst lhs rhs : ℕ)
  | realMul (dst lhs rhs : ℕ)
  | realDiv (dst lhs rhs : ℕ)
  | realExp (dst src : ℕ)
  | realLoad (dst addressRegister : ℕ)
  | realStore (addressRegister src : ℕ)
  | natToReal (dst src : ℕ)
  | branchNatLE (lhs rhs yes no : ℕ)
  | branchRealLE (lhs rhs yes no : ℕ)
  | jump (target : ℕ)
  | halt
  /-- Maximise `Σ_l real[objStart+l] · y_l` over the set accepted by the separation routine, in
  dimension `nat[dimReg]`; the routine reads the query point at `real[pointStart + l]`, accepts
  with `nat[0] = 1`, and on rejection leaves a normal at `real[normalStart + l]` and an offset at
  `real[offsetAddr]`. The optimum is written to `real[outStart + l]`. -/
  | convexOpt (dimReg objStart outStart pointStart normalStart offsetAddr : ℕ)

/-- Machine state: program counter, natural registers, real registers. -/
structure RAMState where
  pc : ℕ
  nat : ℕ → ℕ
  real : ℕ → ℝ

/-- One step of every instruction except `convexOpt` (which only the main run interprets). -/
noncomputable def basicStep (instr : Instr) (s : RAMState) : RAMState :=
  let next := { s with pc := s.pc + 1 }
  match instr with
  | .natConst d v => { next with nat := Function.update s.nat d v }
  | .realConst d v => { next with real := Function.update s.real d (v : ℝ) }
  | .natCopy d a => { next with nat := Function.update s.nat d (s.nat a) }
  | .realCopy d a => { next with real := Function.update s.real d (s.real a) }
  | .natAdd d a b => { next with nat := Function.update s.nat d (s.nat a + s.nat b) }
  | .natSub d a b => { next with nat := Function.update s.nat d (s.nat a - s.nat b) }
  | .natMul d a b => { next with nat := Function.update s.nat d (s.nat a * s.nat b) }
  | .natLoad d a => { next with nat := Function.update s.nat d (s.nat (s.nat a)) }
  | .natStore a r => { next with nat := Function.update s.nat (s.nat a) (s.nat r) }
  | .realAdd d a b => { next with real := Function.update s.real d (s.real a + s.real b) }
  | .realSub d a b => { next with real := Function.update s.real d (s.real a - s.real b) }
  | .realMul d a b => { next with real := Function.update s.real d (s.real a * s.real b) }
  | .realDiv d a b => { next with real := Function.update s.real d (s.real a / s.real b) }
  | .realExp d a => { next with real := Function.update s.real d (Real.exp (s.real a)) }
  | .realLoad d a => { next with real := Function.update s.real d (s.real (s.nat a)) }
  | .realStore a r => { next with real := Function.update s.real (s.nat a) (s.real r) }
  | .natToReal d a => { next with real := Function.update s.real d (s.nat a : ℝ) }
  | .branchNatLE a b y n => { s with pc := if s.nat a ≤ s.nat b then y else n }
  | .branchRealLE a b y n => { s with pc := if s.real a ≤ s.real b then y else n }
  | .jump t => { s with pc := t }
  | .halt => s
  | .convexOpt _ _ _ _ _ _ => s

/-- Run oracle-free code with `fuel` steps; returns the halting state and the step count. A
`convexOpt` inside such code is a failed run. -/
noncomputable def runPlain (code : List Instr) : ℕ → RAMState → Option (RAMState × ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match code[s.pc]? with
    | none => none
    | some .halt => some (s, 0)
    | some (.convexOpt _ _ _ _ _ _) => none
    | some instr => (runPlain code fuel (basicStep instr s)).map fun p => (p.1, p.2 + 1)

/-- Write the point `x ∈ ℝ^d` at `real[pointStart + l]` and restart at `pc = 0`. -/
noncomputable def loadPoint (s : RAMState) (pointStart d : ℕ) (x : Fin d → ℝ) : RAMState where
  pc := 0
  nat := s.nat
  real := fun r => if h : pointStart ≤ r ∧ r - pointStart < d then x ⟨r - pointStart, h.2⟩
    else s.real r

/-- The separation routine, called from state `s`, accepts `x` within `budget` steps. -/
def sepAccepts (sep : List Instr) (budget : ℕ) (s : RAMState) (d pointStart : ℕ)
    (x : Fin d → ℝ) : Prop :=
  ∃ t n, runPlain sep budget (loadPoint s pointStart d x) = some (t, n) ∧ t.nat 0 = 1

/-- The separation routine, called from `s`, is a valid strong separation oracle for the set it
accepts: it halts within `budget` on every point, and every rejected point is strictly separated
from the accepted set by the hyperplane it outputs. -/
def ValidSeparation (sep : List Instr) (budget : ℕ) (s : RAMState)
    (d pointStart normalStart offsetAddr : ℕ) : Prop :=
  ∀ x : Fin d → ℝ, ∃ t n, runPlain sep budget (loadPoint s pointStart d x) = some (t, n) ∧
    (t.nat 0 ≠ 1 →
      t.real offsetAddr < ∑ l : Fin d, t.real (normalStart + l) * x l ∧
      ∀ y, sepAccepts sep budget s d pointStart y →
        ∑ l : Fin d, t.real (normalStart + l) * y l ≤ t.real offsetAddr)

/-- An exact linear-optimisation oracle: whenever the objective attains its maximum on `K`, the
oracle returns a maximiser. Its value is unconstrained otherwise. -/
structure ConvexOracle where
  solve : (d : ℕ) → Set (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  correct : ∀ (d : ℕ) (K : Set (Fin d → ℝ)) (c : Fin d → ℝ),
    (∃ x ∈ K, ∀ y ∈ K, ∑ l, c l * y l ≤ ∑ l, c l * x l) →
      solve d K c ∈ K ∧ ∀ y ∈ K, ∑ l, c l * y l ≤ ∑ l, c l * solve d K c l

/-- A program: main code and separation routine. -/
structure Program where
  main : List Instr
  sep : List Instr

open Classical in
/-- Run a program with `fuel` main steps and separation budget `sepBudget`; returns the halting
state and the number of main steps (each oracle call counts one). -/
noncomputable def run (O : ConvexOracle) (P : Program) (sepBudget : ℕ) :
    ℕ → RAMState → Option (RAMState × ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match P.main[s.pc]? with
    | none => none
    | some .halt => some (s, 0)
    | some (.convexOpt dr cs os ps ns oa) =>
      if ValidSeparation P.sep sepBudget s (s.nat dr) ps ns oa then
        let K : Set (Fin (s.nat dr) → ℝ) := {y | sepAccepts P.sep sepBudget s (s.nat dr) ps y}
        let x := O.solve (s.nat dr) K (fun l => s.real (cs + l))
        (run O P sepBudget fuel
          { pc := s.pc + 1, nat := s.nat,
            real := fun r => if h : os ≤ r ∧ r - os < s.nat dr then x ⟨r - os, h.2⟩
              else s.real r }).map fun p => (p.1, p.2 + 1)
      else none
    | some instr => (run O P sepBudget fuel (basicStep instr s)).map fun p => (p.1, p.2 + 1)

/-- The initial state with natural inputs in registers `0, 1, …` and real memory `reals`. -/
def initState (nats : List ℕ) (reals : ℕ → ℝ) : RAMState where
  pc := 0
  nat := fun r => nats[r]?.getD 0
  real := reals

end StationaryBipMatching


