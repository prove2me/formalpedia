-- Prove2me | Definitions.hex_97.hex_52.Def_MultidimBFM_Oracles
-- name    : MultidimBFM_Oracles
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:05.627483+00:00
-- url     : https://prove2.me/theorems/97523a48-a35a-5ab0-9e56-bf64ce150866
-- title:
--   Oracle access, instance encodings and output decoding for the polytime statements
-- statement:
--   The paper names no machine model; algorithms are programs of the published oracle RAM (`SantaClausNSW.MaxMin.Program`), with bit-cost work.
--
--   1. **Data** (rational instances): every value $v(S)$ and every cost $c_i(S)$ is a rational of bit length at most $\sigma$.
--   2. **Oracle of an instance $(\mathrm{owner},v,c)$** (p. 11, PDF 12): the question $(0,\kappa,\mathbf 1_A)$ with rational $\kappa\ge0$ is answered $\mathbf 1_D$ for some $D\subseteq A$ maximizing $v(D)-\kappa\,c(D)$ over the subsets of $A$ (the demand oracle for the price function $c$, with the restriction to subsets of $A$ that p. 11 assumes; ties broken in any way); $(1,\mathbf 1_S)$ is answered $[v(S)]$ (the value oracle); $(2,i,\mathbf 1_S)$ is answered $[c_i(S)]$ (the cost functions are part of the input). Other questions are unconstrained.
--   3. **Inputs**: the header $n,k,\sigma,\mathrm{owner}(0),\dots,\mathrm{owner}(n-1)$, followed by $B,\mathbf 1_A$ (BFLP), by $\kappa,\mathrm{Val},\mathbf 1_A$ (CDLP) or by $B$ (OPT_Alg). The size of an instance is $\sigma$ plus the bit length of the input list.
--   4. **Outputs**: a sparse LP solution is written as $K$ followed by $K$ blocks (mass $x_r$, indicator of $S_r$), decoded to $x_S=\sum_{r:S_r=S}x_r$; a set is written as its indicator list. Every list decodes, so no output is excluded by the format.
--   5. **Polytime**: a fixed deterministic program and a fixed polynomial $p$ such that every run halts with work at most $p(\text{size})$ and every output satisfies the claim.
--
--   **Formalization Note** Only the price function $c$ of the instance itself is offered to the demand port; this is all the algorithms of Theorems 2.1 and 8.1 query (the duals' separation problems are $\max_{S\subseteq A}v(S)-\kappa c(S)$), and a program that succeeds with less oracle power is a stronger result.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §2 'Oracles used for accessing v', p. 11, PDF 12; §8.1, p. 35, PDF 36

import Mathlib
import Definitions.hex_8b.hex_5f.Def_SantaClausNSW_MaxMin_Machine
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition

namespace MultidimBFM

open Finset SantaClausNSW.MaxMin

/-!
# Oracle access, instance encodings and output decoding (Theorems 2.1 and 8.1)

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, §2 "Oracles used for accessing v" (p. 11, PDF 12) and §8.1 (p. 35, PDF 36).

The paper names no machine model. Algorithms are programs of the published oracle RAM
`SantaClausNSW.MaxMin.Program` (exact rationals, bit-cost work, one oracle port), and "polytime"
means: every run halts within `p(σ + |input|)` work for a fixed polynomial `p`, where `|input|` is
the bit length of the input list and `σ` bounds the bit length of every value `v(S)` and `c_i(S)`.

The oracle `O` of an instance `(owner, v, c)` answers three kinds of questions:
* `0, κ, 1_A` (rational `κ ≥ 0`, `A ⊆ U`) — the demand oracle of p. 11 with price function `c`,
  restricted to subsets of `A` (the flexibility assumed on p. 11, PDF 12): the answer is `1_D` for a
  set `D ⊆ A` maximizing `v(D) − κ·c(D)` over the subsets of `A`, ties broken in any way;
* `1, 1_S` — the value oracle for `v` ("in addition to a value oracle", p. 11): the answer `[v(S)]`;
* `2, i, 1_S` — the cost functions, part of the input `(v, B, c)`: the answer `[c_i(S)]`.
Other questions are unconstrained.
-/

/-- The indicator list `(1_{e ∈ S})_{e < n}` of a set of items. -/
def encSet {n : ℕ} (S : Finset (Fin n)) : List ℚ :=
  List.ofFn (fun e : Fin n => if e ∈ S then 1 else 0)

/-- The set of items `e < n` whose entry at position `off + e` of `l` equals `1`. Every list decodes
to a set. -/
def decSetAt (n : ℕ) (l : List ℚ) (off : ℕ) : Finset (Fin n) :=
  univ.filter (fun e : Fin n => l.getD (off + (e : ℕ)) 0 = 1)

/-- `x` is a rational number of bit length at most `σ`. -/
def IsRatBounded (σ : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℚ, (q : ℝ) = x ∧ bitSizeQ q ≤ σ

/-- Every value `v(S)` and every cost `c_i(S)` is a rational of bit length at most `σ`. -/
def IsRatInstance {n k : ℕ} (σ : ℕ) (v : Finset (Fin n) → ℝ) (c : Profile n k) : Prop :=
  (∀ S, IsRatBounded σ (v S)) ∧ ∀ i S, IsRatBounded σ (c i S)

/-- `O` is a correct oracle for the instance `(owner, v, c)`: the demand port (price function
`κ · c`, optimizing over the subsets of a given `A`), the value port of `v` and the cost port of
`c`, as described in the module docstring. -/
def IsInstanceOracle {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (c : Profile n k) (O : Oracle) : Prop :=
  (∀ (κ : ℚ) (A : Finset (Fin n)), 0 ≤ κ →
    ∃ D : Finset (Fin n), O (0 :: κ :: encSet A) = encSet D ∧ D ⊆ A ∧
      ∀ T, T ⊆ A → v T - κ * totalCost owner c T ≤ v D - κ * totalCost owner c D) ∧
  (∀ S : Finset (Fin n), ∃ r : ℚ, O (1 :: encSet S) = [r] ∧ (r : ℝ) = v S) ∧
  (∀ (i : Fin k) (S : Finset (Fin n)), ∃ r : ℚ,
    O (2 :: ((i : ℕ) : ℚ) :: encSet S) = [r] ∧ (r : ℝ) = c i S)

/-- The program makes no random choices (no `coin`, no `sample` instruction). -/
def IsDeterministic (P : Program) : Prop :=
  ∀ ins ∈ P, (∀ i : ℤ, ins ≠ Instr.coin i) ∧ ∀ i j l : ℤ, ins ≠ Instr.sample i j l

/-- The instance header `n, k, σ` followed by the owners `owner(0), …, owner(n−1)`. -/
def headerInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) : List ℚ :=
  [(n : ℚ), (k : ℚ), (σ : ℚ)] ++ List.ofFn (fun e : Fin n => ((owner e : ℕ) : ℚ))

/-- The input of BFLP(A) (Theorem 2.1(a)): header, budget `B`, then `1_A`. -/
def bflpInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) (A : Finset (Fin n)) :
    List ℚ :=
  headerInput owner σ ++ (B :: encSet A)

/-- The input of CDLP(A) (Theorem 2.1(b)): header, `κ`, `Val`, then `1_A`. -/
def cdlpInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (κ Val : ℚ) (A : Finset (Fin n)) :
    List ℚ :=
  headerInput owner σ ++ (κ :: Val :: encSet A)

/-- The input of the OPT_Alg problem (Theorem 8.1): header, then the budget `B`. -/
def optAlgInput {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) : List ℚ :=
  headerInput owner σ ++ [B]

/-- The size of an instance: `σ` plus the bit length of the input list. -/
def instSize (σ : ℕ) (input : List ℚ) : ℕ := σ + listBits input

/-- The number `K` of (mass, set) pairs of an output LP solution: entry `0`. -/
def solCountOf (l : List ℚ) : ℕ := (⌊l.getD 0 0⌋).toNat

/-- The sparse LP solution written by an output list: pair `r < K` occupies the `n + 1` entries
from `1 + r(n + 1)`, the mass `x_r` followed by the indicator of the set `S_r`; repeated sets add
up, and every set not listed gets `0`. Every list decodes to a vector. -/
noncomputable def decSol (n : ℕ) (l : List ℚ) : Finset (Fin n) → ℝ :=
  fun S => ∑ r ∈ range (solCountOf l),
    if decSetAt n l (1 + r * (n + 1) + 1) = S then ((l.getD (1 + r * (n + 1)) 0 : ℚ) : ℝ) else 0

/-- Every run of `P` (with oracle `O`, on `input`, after `b + 1` steps) ends with an output list
satisfying `E`. With `HaltsWithin P O input b`, these are exactly the final outputs. -/
def AllOutputs (P : Program) (O : Oracle) (input : List ℚ) (b : ℕ) (E : List ℚ → Prop) : Prop :=
  ∀ s ∈ (run P O (b + 1) (initState input)).support, E (outList s.mem)

end MultidimBFM


