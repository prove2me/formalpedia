-- Prove2me | Definitions.hex_a0.hex_d3.Def_AHU_PathProblems_Algorithm55
-- name    : AHU_PathProblems_Algorithm55
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:33.623529+00:00
-- url     : https://prove2.me/theorems/a0d369d5-bce9-5d1d-8ffd-d64442e63df3
-- title:
--   Algorithm 5.5 (computation of costs between vertices) as printed, counting its $+$, $\cdot$, $*$ operations
-- statement:
--   Algorithm 5.5 on $v_1,\dots,v_n$ with labeling $l$:
--
--   1. for $i\leftarrow1$ until $n$ do $C^0_{ii}\leftarrow1+l(v_i,v_i)$;
--   2. for $1\le i,j\le n$ and $i\ne j$ do $C^0_{ij}\leftarrow l(v_i,v_j)$;
--   3. for $k\leftarrow1$ until $n$ do
--   4. for $1\le i,j\le n$ do
--   5. $C^k_{ij}\leftarrow C^{k-1}_{ij}+C^{k-1}_{ik}\cdot(C^{k-1}_{kk})^*\cdot C^{k-1}_{kj}$;
--   6. for $1\le i,j\le n$ do $c(v_i,v_j)\leftarrow C^n_{ij}$.
--
--   The program is written as printed. Every right-hand side in line 5 refers to the matrix $C^{k-1}$ of the previous pass, and the products are evaluated left to right. Each semiring operation $+$, $\cdot$, $*$ adds one to a counter, so the program returns the matrix $C^n$ (its output) and the number of $+$, $\cdot$, $*$ operations it performed. Assignments are not counted.
--
--   **Formalization Note** The counter is the state of a `StateM` monad. A sanity check in the module evaluates the count to $n+4n^3$ at $n=2$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.6, p. 198 (Algorithm 5.5)

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring

namespace AHU.PathProblems

/-!
# Algorithm 5.5 (computation of costs between vertices), with its operation count

AHU 1974, §5.6, p. 198 (PDF 207). Vertices `v₁, …, v_n` are `Fin n` (`v_i ↦ i − 1`), the labeling
is `l : Fin n → Fin n → S`. The program is written as printed; each semiring operation `+`, `·`,
`*` goes through `opAdd`, `opMul`, `opStar`, which also add one to a counter (the state of the
`StateM (ULift ℕ)` monad; `ULift` only lifts `ℕ` to the universe of `S`), so the number of operations the algorithm performs is the final counter.
Assignments (`←`) cost nothing in this count; the theorem counts `+`, `·` and `*` only.

```
begin
1.   for i ← 1 until n do C⁰_ii ← 1 + l(v_i, v_i);
2.   for 1 ≤ i, j ≤ n and i ≠ j do C⁰_ij ← l(v_i, v_j);
3.   for k ← 1 until n do
4.     for 1 ≤ i, j ≤ n do
5.       C^k_ij ← C^{k−1}_ij + C^{k−1}_ik · (C^{k−1}_kk)* · C^{k−1}_kj;
6.   for 1 ≤ i, j ≤ n do c(v_i, v_j) ← C^n_ij
end
```

In line 5 every right-hand side refers to the matrix `C^{k−1}` of the previous pass (`D` below);
the three-fold product is evaluated left to right.
-/

universe u

/-- One semiring addition, counted. -/
def opAdd {S : Type u} [Semiring S] (a b : S) : StateM (ULift.{u} ℕ) S := do
  modify fun c => ⟨c.down + 1⟩
  pure (a + b)

/-- One semiring multiplication, counted. -/
def opMul {S : Type u} [Semiring S] (a b : S) : StateM (ULift.{u} ℕ) S := do
  modify fun c => ⟨c.down + 1⟩
  pure (a * b)

/-- One closure operation `a ↦ a*`, counted. -/
def opStar {S : Type u} [Semiring S] [CountableSum S] (a : S) : StateM (ULift.{u} ℕ) S := do
  modify fun c => ⟨c.down + 1⟩
  pure (cstar a)

/-- Algorithm 5.5 as printed (p. 198); returns the matrix `C^n`, whose `ij` entry is the output
`c(v_i, v_j)` of line 6. -/
def algorithm55 {S : Type u} [Semiring S] [CountableSum S] (n : ℕ) (l : Fin n → Fin n → S) :
    StateM (ULift.{u} ℕ) (Fin n → Fin n → S) := do
  let mut C : Fin n → Fin n → S := fun _ _ => 0
  -- line 1
  for i in List.finRange n do
    let x ← opAdd 1 (l i i)
    C := Function.update C i (Function.update (C i) i x)
  -- line 2
  for i in List.finRange n do
    for j in List.finRange n do
      if i ≠ j then
        C := Function.update C i (Function.update (C i) j (l i j))
  -- lines 3–5
  for k in List.finRange n do
    let D := C
    for i in List.finRange n do
      for j in List.finRange n do
        let x ← opStar (D k k)
        let y ← opMul (D i k) x
        let z ← opMul y (D k j)
        let w ← opAdd (D i j) z
        C := Function.update C i (Function.update (C i) j w)
  -- line 6
  return C

/-- The output `c(v_i, v_j) ← C^n_ij` of Algorithm 5.5 (line 6). -/
def alg55Output {S : Type u} [Semiring S] [CountableSum S] (n : ℕ) (l : Fin n → Fin n → S) :
    Fin n → Fin n → S :=
  (algorithm55 n l).run' ⟨0⟩

/-- The number of `+`, `·` and `*` operations performed by Algorithm 5.5. -/
def alg55Ops {S : Type u} [Semiring S] [CountableSum S] (n : ℕ) (l : Fin n → Fin n → S) : ℕ :=
  ((algorithm55 n l).run ⟨0⟩).2.down

/-- Sanity check of the count (with a placeholder `csum` on `ℕ`; the count does not depend on the
semiring): for `n = 2` the algorithm performs `n + 4n³ = 34` operations. -/
example : @alg55Ops ℕ _ ⟨fun _ => 0⟩ 2 (fun _ _ => 0) = 2 + 4 * 2 ^ 3 := by rfl

end AHU.PathProblems


