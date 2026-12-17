-- Prove2me | Definitions.hex_13.hex_d0.Def_KeychainProblem_Algorithm1
-- name    : KeychainProblem_Algorithm1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:33.095677+00:00
-- url     : https://prove2.me/theorems/13d03bba-e624-5424-ab91-28b0343233bb
-- title:
--   Algorithm 1: disjoint maximum-weight antichains on a forest
-- statement:
--   A forest on nodes $[N]$ is given by a parent map (some depth function decreases from child to parent). An **antichain** is a set of nodes no one of which is an ancestor of another.
--
--   **Algorithm 1**: $\mathrm{OPT}[i,0]=0$ and $\mathrm{OPT}[i,u]=\max\{\sum_{j\in\mathrm{CHILD}(i)}\mathrm{OPT}[j,u],\;w_i+\sum_{j\in\mathrm{CHILD}(i)}\mathrm{OPT}[j,u-1]\}$, then backtracking. Node $i$ joins antichain $u$ exactly when the second branch is strictly larger (ties exclude $i$). The program is run from every root, and its output is $A_1,\dots,A_k$. Weights are rational, of any sign. The input code holds $N$ and $k$ in unary.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Appendix E.2, Algorithm 1 (pp. 36–37)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity

namespace KeychainProblem

/-!
# Algorithm 1: at most `k` disjoint maximum-weight antichains on a vertex-weighted forest

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Appendix E.2, Algorithm 1 and Lemma 3 (pp. 36–37).

The dynamic program: `OPT[i, 0] = 0` and, for `u = 1, …, k`,
`OPT[i, u] = max {Σ_{j ∈ CHILD(i)} OPT[j, u], w_i + Σ_{j ∈ CHILD(i)} OPT[j, u − 1]}`,
followed by backtracking to recover antichains `A_1, …, A_k`.

**Formalization Note.**
* A forest on the nodes `Fin N` is given by a parent map `par : Fin N → Option (Fin N)` (`none`
  for a root); it is a forest when some depth function strictly decreases from a node to its
  parent (`IsForest`). `j` is an ancestor of `i` when `j` is reached from `i` by one or more
  parent steps; an antichain of the forest is a set of nodes no one of which is an ancestor of
  another. Vertex weights are rational and of any sign (Algorithm 1 is run with `w − p` for
  demand queries, p. 38).
* `alg1Opt par w f i u` is `OPT[i, u]` computed with recursion depth `f` (a fuel argument;
  `N` levels suffice on a forest of `N` nodes). `alg1Back` is the backtracking: node `i` is put
  into antichain number `u` exactly when the second branch of the maximum is strictly larger
  (ties are broken towards excluding `i`; the paper leaves tie-breaking open).
* On a forest the program is run from every root and the results are combined (the paper's
  pseudo-code leaves the combination of the trees of a forest implicit); `alg1Antichains par w k`
  are the resulting `A_1, …, A_k` (indices `0, …, k − 1`).
* Codes: the input `(N, par, w, k)` with `N` and `k` in unary; the output is the `k` antichains
  as bit vectors.
-/

/-- The `t`-th iterated parent of `i` (`t = 0`: `i` itself). -/
def iterParent {N : ℕ} (par : Fin N → Option (Fin N)) : ℕ → Fin N → Option (Fin N)
  | 0, i => some i
  | t + 1, i => (iterParent par t i).bind par

/-- `par` describes a forest: a depth function strictly decreases from a node to its parent. -/
def IsForest {N : ℕ} (par : Fin N → Option (Fin N)) : Prop :=
  ∃ d : Fin N → ℕ, ∀ i j, par i = some j → d j < d i

/-- `j` is a (proper) ancestor of `i`. -/
def IsAncestor {N : ℕ} (par : Fin N → Option (Fin N)) (j i : Fin N) : Prop :=
  ∃ t : ℕ, iterParent par (t + 1) i = some j

/-- An antichain of the forest: no element is an ancestor of another. -/
def IsForestAntichain {N : ℕ} (par : Fin N → Option (Fin N)) (A : Finset (Fin N)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ IsAncestor par i j

/-- The children of `i`. -/
def children {N : ℕ} (par : Fin N → Option (Fin N)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => par j = some i)

/-- The table `OPT[i, u]` of Algorithm 1, with recursion fuel `f`. -/
def alg1Opt {N : ℕ} (par : Fin N → Option (Fin N)) (w : Fin N → ℚ) :
    ℕ → Fin N → ℕ → ℚ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | f + 1, i, u + 1 =>
      max (∑ j ∈ children par i, alg1Opt par w f j (u + 1))
        (w i + ∑ j ∈ children par i, alg1Opt par w f j u)

/-- Backtracking of Algorithm 1: the selected nodes, each with the number (`1, …, u`) of the
antichain it is put into. -/
def alg1Back {N : ℕ} (par : Fin N → Option (Fin N)) (w : Fin N → ℚ) :
    ℕ → Fin N → ℕ → Finset (Fin N × ℕ)
  | 0, _, _ => ∅
  | _ + 1, _, 0 => ∅
  | f + 1, i, u + 1 =>
      if (∑ j ∈ children par i, alg1Opt par w f j (u + 1)) <
          w i + ∑ j ∈ children par i, alg1Opt par w f j u then
        insert (i, u + 1) ((children par i).biUnion (fun j => alg1Back par w f j u))
      else (children par i).biUnion (fun j => alg1Back par w f j (u + 1))

/-- The output of Algorithm 1 on the forest `par` with weights `w` and `k` antichains: the
antichains `A_0, …, A_{k−1}` (the paper's `A_1, …, A_k`), every root processed with fuel `N`. -/
def alg1Antichains {N : ℕ} (par : Fin N → Option (Fin N)) (w : Fin N → ℚ) (k : ℕ) :
    Fin k → Finset (Fin N) :=
  fun l => Finset.univ.filter (fun i =>
    (i, l.val + 1) ∈ (Finset.univ.filter (fun r => par r = none)).biUnion
      (fun r => alg1Back par w N r k))

/-- Code of an input `(N, par, w, k)` of Algorithm 1. -/
def alg1InputCode {N : ℕ} (par : Fin N → Option (Fin N)) (w : Fin N → ℚ) (k : ℕ) : Code :=
  .list [unary N, .list (List.ofFn (fun i => optCode (par i))), ratVecCode w, unary k]

/-- Code of `k` sets of nodes. -/
def setFamilyCode {N k : ℕ} (A : Fin k → Finset (Fin N)) : Code :=
  .list (List.ofFn (fun l => setCode (A l)))

end KeychainProblem


