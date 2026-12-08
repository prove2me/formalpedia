-- Prove2me | Definitions.hex_bf.hex_e6.Def_ProductStateApprox_CSP
-- name    : ProductStateApprox_CSP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:58.646125+00:00
-- url     : https://prove2.me/theorems/bfe6cd9c-afdd-5f48-997b-07424e4fa811
-- title:
--   2-CSPs, unsat, regular constraint graphs, bitstring encoding, and NP-hardness of promise problems
-- statement:
--   Objects of Section 1.1 and Proposition 10.
--
--   * A **2-CSP** has $N$ variables over the alphabet $\Sigma=[s]$ and a list of constraints, each on two distinct variables $u\ne v$ and given by the set of allowed value pairs (a truth table $\Sigma\times\Sigma\to\{0,1\}$). A well-formed instance has $s\ge1$ and at least one constraint. Its constraint graph joins the two variables of each constraint; it has **degree $D$** when every variable occurs in exactly $D$ constraints.
--   * $\operatorname{unsat}(C)$ is the least fraction of violated constraints over all assignments (Section 1.1).
--   * Instances are encoded as bitstrings: $N$ and $s$ in unary, then each constraint's two variables in unary and its $s\times s$ truth table, each as a self-delimiting block.
--   * A **promise problem** $(\mathrm{YES},\mathrm{NO})$ on bitstrings is **NP-hard** when every decision problem $L\in\mathrm{NP}$ reduces to it by a deterministic polynomial-time map $f$: $L(x)$ true implies $f(x)\in\mathrm{YES}$ and $L(x)$ false implies $f(x)\in\mathrm{NO}$. For $\mathrm{NO}=\mathrm{YES}^c$ this is NP-hardness of the language $\mathrm{YES}$ under Karp reductions.
--   * Proposition 10's problem: YES = encodings of well-formed 2-CSPs with a constraint graph of degree $D\ge1$ and $\operatorname{unsat}(C)=0$; NO = those with $\operatorname{unsat}(C)\ge c|\Sigma|^\alpha/D^\beta$.
--
--   **Formalization Note** NP and polynomial-time computability are the published `PvsNP` definitions (Mathlib's `TM2ComputableInPolyTime` with the canonical bitstring encodings). Unary numbers keep the encoding polynomial: a well-formed instance of degree $D\ge1$ has at least $N/2$ constraints, each carrying an $s^2$-bit table.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Section 1.1 (p. 3, footnote 2), Proposition 10 (p. 9)

import Mathlib
import Definitions.hex_f1.hex_1f.Def_PvsNP_complexity_classes

namespace ProductStateApprox

/-!
# 2-CSPs, unsat, regular constraint graphs, and NP-hardness of promise problems

Brandão, Harrow, arXiv:1310.0017v2, Section 1.1 (p. 3, footnote 2) and Proposition 10 (p. 9).

* A **2-CSP** has `N` variables over the alphabet `Σ = Fin s` and a list of constraints, each on
  two distinct variables `u ≠ v` and given by its truth table `R : Σ × Σ → Bool` (the allowed
  pairs). Its constraint graph joins the two variables of each constraint (constraints may repeat).
* `unsat C` is the least fraction of violated constraints over all assignments (Section 1.1).
* The constraint graph has **degree `D`** when every variable occurs in exactly `D` constraints
  (`D`-regular).
* Instances are written as bitstrings with the self-delimiting blocks of
  `PvsNP.BitstringEncoding.delimit` (unary numbers, then each constraint's endpoints and truth
  table).
* A **promise problem** `(YES, NO)` on bitstrings is NP-hard when every problem `L` in `NP`
  (`PvsNP.NP`, polynomial-time verifiers) reduces to it by a polynomial-time map `f`
  (`PvsNP.IsPolyTime`, deterministic Karp reduction): `L x → f x ∈ YES` and `¬ L x → f x ∈ NO`.
  For `NO = YESᶜ` this is NP-hardness of the language `YES`.
-/

/-- A 2-CSP instance: `N` variables, alphabet `Fin s`, and a list of constraints `(u, v, R)`, the
constraint on the variables `u, v` allowing the value pairs `(a, b)` with `R a b = true`. -/
structure CSP2 where
  /-- The number of variables. -/
  N : ℕ
  /-- The alphabet size `|Σ|`. -/
  s : ℕ
  /-- The constraints `(u, v, R)`. -/
  cons : List (Fin N × Fin N × (Fin s → Fin s → Bool))

namespace CSP2

/-- A well-formed instance: nonempty alphabet, at least one constraint, and every constraint acts
on two distinct variables. -/
def WellFormed (C : CSP2) : Prop :=
  1 ≤ C.s ∧ C.cons ≠ [] ∧ ∀ c ∈ C.cons, c.1 ≠ c.2.1

/-- The constraint graph of `C` has degree `D`: every variable occurs in exactly `D` constraints. -/
def IsRegularOfDegree (C : CSP2) (D : ℕ) : Prop :=
  ∀ w : Fin C.N, C.cons.countP (fun c => decide (c.1 = w ∨ c.2.1 = w)) = D

/-- The fraction of constraints of `C` violated by the assignment `a`. -/
noncomputable def violatedFraction (C : CSP2) (a : Fin C.N → Fin C.s) : ℝ :=
  (C.cons.countP (fun c => !(c.2.2 (a c.1) (a c.2.1))) : ℝ) / (C.cons.length : ℝ)

/-- `unsat(C)`: the fraction of constraints violated by the best assignment (Section 1.1). -/
noncomputable def unsat (C : CSP2) : ℝ :=
  sInf (Set.range C.violatedFraction)

/-- The unary block encoding a natural number. -/
def encNat (k : ℕ) : List Bool := PvsNP.BitstringEncoding.delimit (List.replicate k true)

/-- The bitstring encoding of an instance: `N` and `s` in unary, then for each constraint its two
variables in unary and its `s × s` truth table, each as a self-delimiting block. -/
def encode (C : CSP2) : List Bool :=
  encNat C.N ++ encNat C.s ++
    C.cons.flatMap fun c => encNat c.1.val ++ encNat c.2.1.val ++
      PvsNP.BitstringEncoding.delimit
        ((List.finRange C.s).flatMap fun a => (List.finRange C.s).map fun b => c.2.2 a b)

end CSP2

/-- NP-hardness of a promise problem `(YES, NO)` on bitstrings under deterministic
polynomial-time many-one (Karp) reductions. -/
def PromiseNPHard (YES NO : Set (List Bool)) : Prop :=
  ∀ L ∈ PvsNP.NP, ∃ f : List Bool → List Bool, PvsNP.IsPolyTime f ∧
    ∀ x, (L x = true → f x ∈ YES) ∧ (L x = false → f x ∈ NO)

/-- The YES instances of Proposition 10: encodings of well-formed 2-CSPs with a constraint graph
of degree `D ≥ 1` and `unsat(C) = 0`. -/
def gapCSPYes : Set (List Bool) :=
  {w | ∃ (C : CSP2) (D : ℕ), C.WellFormed ∧ 1 ≤ D ∧ C.IsRegularOfDegree D ∧ C.unsat = 0 ∧
    w = C.encode}

/-- The NO instances of Proposition 10 for constants `c, α, β`: encodings of well-formed 2-CSPs
with a constraint graph of degree `D ≥ 1` and `unsat(C) ≥ c |Σ|^α / D^β`. -/
def gapCSPNo (c α β : ℝ) : Set (List Bool) :=
  {w | ∃ (C : CSP2) (D : ℕ), C.WellFormed ∧ 1 ≤ D ∧ C.IsRegularOfDegree D ∧
    c * (C.s : ℝ) ^ α / (D : ℝ) ^ β ≤ C.unsat ∧ w = C.encode}

end ProductStateApprox


