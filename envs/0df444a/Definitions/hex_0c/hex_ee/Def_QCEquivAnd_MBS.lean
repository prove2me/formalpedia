-- Prove2me | Definitions.hex_0c.hex_ee.Def_QCEquivAnd_MBS
-- name    : QCEquivAnd_MBS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:57.993324+00:00
-- url     : https://prove2.me/theorems/0cee5793-43ea-52c2-b450-2e0752476f0c
-- title:
--   Monotone block sensitivity $\mathrm{MBS}(f)$
-- statement:
--   Let $f:\{0,1\}^n\to\{0,1\}$. A set $B\subseteq[n]$ is a **sensitive 0-block** of $f$ at $x$ if $x_i=0$ for all $i\in B$ and $f(x)\neq f(x\oplus 1_B)$. $\mathrm{MBS}(f,x)$ is the maximum number of pairwise disjoint sensitive 0-blocks of $f$ at $x$, and
--   $$\mathrm{MBS}(f)=\max_{x\in\{0,1\}^n}\mathrm{MBS}(f,x).$$
--
--   Claim 4.7 turns monotone block sensitivity into lower bounds on randomized and quantum communication.
--
--   **Formalization Note** The maximum over families of blocks is a supremum of natural numbers over a nonempty bounded set (a sensitive block is nonempty, so there are at most $n$ of them).
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 17, Definition 4.3

import Mathlib
import Definitions.hex_28.hex_09.Def_QCEquivAnd_Poly

/-!
# Monotone block sensitivity

arXiv:2606.03249v1, Definition 4.3, p. 17.
-/

noncomputable section

open Finset

namespace QCEquivAnd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x ⊕ 1_B`: flip the bits of `x` in `B`. -/
def flipBlock (x : Cube ι) (B : Finset ι) : Cube ι := fun i => xor (x i) (decide (i ∈ B))

/-- `B` is a sensitive 0-block of `f` at `x`: `x_i = 0` for all `i ∈ B` and
`f(x) ≠ f(x ⊕ 1_B)`. -/
def IsSensitiveZeroBlock (f : Cube ι → Bool) (x : Cube ι) (B : Finset ι) : Prop :=
  (∀ i ∈ B, x i = false) ∧ f x ≠ f (flipBlock x B)

/-- `MBS(f, x)`: the maximum number of pairwise disjoint sensitive 0-blocks of `f` at `x`. -/
def mbsAt (f : Cube ι → Bool) (x : Cube ι) : ℕ :=
  sSup {k : ℕ | ∃ B : Fin k → Finset ι, (∀ j, IsSensitiveZeroBlock f x (B j)) ∧
    Pairwise fun j j' => Disjoint (B j) (B j')}

/-- The monotone block sensitivity `MBS(f) = max_x MBS(f, x)` (Definition 4.3). -/
def MBS (f : Cube ι → Bool) : ℕ := univ.sup (mbsAt f)

end QCEquivAnd


