-- Prove2me | Definitions.hex_c5.hex_bc.Def_CityGG
-- name    : CityGG
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T12:14:51.196601+00:00
-- url     : https://prove2.me/theorems/c5bc0ecb-94b5-5abf-a012-557aedea2dbd
-- title:
--   Generic algorithms in Maurer's model and the DLOG, CDH and DDH games
-- statement:
--   Fix a prime $p$; the group of order $p$ is written additively as $\mathbb Z_p$, a register value $v$ standing for $g^v$. A **generic algorithm** with outputs in $\alpha$ holds a list of registers it cannot read and is an adaptive tree with three kinds of nodes:
--
--   - $\mathsf{out}(a)$: stop and output $a$;
--   - $\mathsf{sub}(i,j,T)$: append the register $\mathrm{reg}_i-\mathrm{reg}_j$ (one group operation) and continue with $T$;
--   - $\mathsf{eq}(i,j,k)$: ask whether $\mathrm{reg}_i=\mathrm{reg}_j$ and continue with $k(b)$ for the answer $b$.
--
--   Reading an index that does not exist returns register $0$. Execution is defined for any register type with subtraction and decidable equality, so the same algorithm can also be run formally on coefficient vectors. An algorithm is **$(m,e)$-bounded** if on every path it makes at most $m$ group operations and at most $e$ equality queries.
--
--   Probabilities are uniform over the secrets. **DLOG:** registers start as $(1,x)$ and the algorithm succeeds if it outputs $x$. **CDH:** registers start as $(1,x,y)$; the algorithm outputs a register index and succeeds if that register holds $xy$. **DDH:** the advantage is $|\Pr[T(1,x,y,xy)=1]-\Pr[T(1,x,y,z)=1]|$.
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Mathlib

/-!
# Generic-group lower bounds (Shoup, Maurer)

Maurer's generic group model for a cyclic group of prime order `p`, written additively as
`ZMod p` (the register value `v` stands for the group element `g^v`). A generic algorithm
holds registers that it cannot read. It may append the difference of two registers (one group
operation) and ask whether two registers are equal; finally it outputs a value. Reading a
register index that does not exist returns the first register.

The model is polymorphic in the register type, so the same `run` also executes an algorithm
"formally" on coefficient vectors.
-/

namespace CityGG

/-- A deterministic generic algorithm with output type `α`, as an adaptive tree. -/
inductive GAlg (α : Type) where
  /-- Stop and output a value. -/
  | out : α → GAlg α
  /-- Append the register `reg i - reg j`. -/
  | sub : ℕ → ℕ → GAlg α → GAlg α
  /-- Ask whether `reg i = reg j`. -/
  | eq : ℕ → ℕ → (Bool → GAlg α) → GAlg α

namespace GAlg

variable {α : Type} {R : Type} [Sub R] [Inhabited R] [DecidableEq R]

/-- Register `i` (the first register if `i` is out of range). -/
def read (regs : List R) (i : ℕ) : R := regs.getD i (regs.headD default)

/-- Run the algorithm on the given initial registers; returns the output and the final
registers. -/
def run : List R → GAlg α → α × List R
  | regs, out a => (a, regs)
  | regs, sub i j T => run (regs ++ [read regs i - read regs j]) T
  | regs, eq i j k => run regs (k (decide (read regs i = read regs j)))

/-- On every path, at most `m` group operations and at most `e` equality queries. -/
def Bounded : GAlg α → ℕ → ℕ → Prop
  | out _, _, _ => True
  | sub _ _ T, m, e => 0 < m ∧ Bounded T (m - 1) e
  | eq _ _ k, m, e => 0 < e ∧ ∀ b, Bounded (k b) m (e - 1)

end GAlg

/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

variable (p : ℕ) [Fact p.Prime]

/-- DLOG: registers start as `(g, g^x)`; success if the output is `x`. -/
noncomputable def dlogSucc (T : GAlg (ZMod p)) : ℝ :=
  prob fun x : ZMod p => (T.run [1, x]).1 = x

/-- CDH: registers start as `(g, g^x, g^y)`; the algorithm outputs a register index, and
succeeds if that register holds `g^{xy}`. -/
noncomputable def cdhSucc (T : GAlg ℕ) : ℝ :=
  prob fun w : ZMod p × ZMod p =>
    GAlg.read (T.run [1, w.1, w.2]).2 (T.run [1, w.1, w.2]).1 = w.1 * w.2

/-- DDH: distinguishing `(g, g^x, g^y, g^{xy})` from `(g, g^x, g^y, g^z)`. -/
noncomputable def ddhAdv (T : GAlg Bool) : ℝ :=
  |prob (fun w : ZMod p × ZMod p => (T.run [1, w.1, w.2, w.1 * w.2]).1 = true) -
    prob (fun w : ZMod p × ZMod p × ZMod p => (T.run [1, w.1, w.2.1, w.2.2]).1 = true)|

end CityGG


