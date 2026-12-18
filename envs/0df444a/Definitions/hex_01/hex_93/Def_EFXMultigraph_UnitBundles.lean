-- Prove2me | Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
-- name    : EFXMultigraph_UnitBundles
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:52.903492+00:00
-- url     : https://prove2.me/theorems/01931446-f37a-519a-be7b-f148abb0dae0
-- title:
--   Definition 2.2 and Appendix A — unit bundles, the PR and modified PR algorithms, Algorithm 5, and polynomial-time construction
-- statement:
--   **Unit bundles (Definition 2.2).** For every ordered pair of agents $(i,j)$, $a_{i,j}\sqcup b_{i,j}=E_{i,j}$ is a partition in which both bundles are EFX-feasible for agent $j$ and $a_{i,j}\succeq_i b_{i,j}$, and
--   $v_i(a_{i,j})\ge\max(v_i(a_{j,i}),v_i(b_{j,i}))\ge\min(v_i(a_{j,i}),v_i(b_{j,i}))\ge v_i(b_{i,j})$ (the same with $i,j$ exchanged). A unit bundle is any $a_{i,j}$ or $b_{i,j}$ with $i\ne j$.
--
--   **PR algorithm (p. 29).** On bundles $Y=(Y_1,\dots,Y_k)$ and a monotone $v$: while a least valuable bundle $Y_j$ is not EFX-feasible, there are $i$ and $g\in Y_i$ with $v(Y_j)<v(Y_i\setminus g)$; move $g$ from $Y_i$ to $Y_j$. **Modified PR** on two bundles moves a good $g\in\arg\max_{x\in Y_i}v(Y_i\setminus x)$; $PR(S_1,S_2,v)$ denotes its output.
--
--   **Algorithm 5 (p. 31).** $(Z^{(1)})\leftarrow PR(E_{i,j},\emptyset,v_i)$, $(Y^{(1)})\leftarrow PR(Z^{(1)},v_j)$; while $|v_i(Y^{(t)}_1)-v_i(Y^{(t)}_2)|<|v_i(Z^{(t)}_1)-v_i(Z^{(t)}_2)|$: $t\leftarrow t+1$, $Z^{(t)}\leftarrow PR(Y^{(t-1)},v_i)$; if $|v_j(Y^{(t-1)}_1)-v_j(Y^{(t-1)}_2)|\le|v_j(Z^{(t)}_1)-v_j(Z^{(t)}_2)|$ then $Y^{(t)}\leftarrow Y^{(t-1)}$ and break, else $Y^{(t)}\leftarrow PR(Z^{(t)},v_j)$. Finally $\{a_{i,j},b_{i,j}\}=\{Y^{(t)}_1,Y^{(t)}_2\}$ with $a_{i,j}\succeq_ib_{i,j}$ and $\{a_{j,i},b_{j,i}\}=\{Z^{(t)}_1,Z^{(t)}_2\}$ with $a_{j,i}\succeq_jb_{j,i}$.
--
--   **Polynomial-time construction.** `PolyTimeFrom P Q` says: one value-oracle program, given the multigraph, the unit-bundle tables and an allocation $X$, outputs $Y$ with $Q$ for every cancelable instance, unit bundles and $X$ satisfying $P$, using at most $p(n+m)$ queries. `PolyTimeEFXFrom P` is the case "$Y$ is a complete EFX allocation".
--
--   **Formalization Note.** All procedures are transition relations; ties (least bundle, moved good) are not broken, so statements about outputs hold for every resolution. `ModPRStep` keeps bundle positions. An `Alg5Trace` records $k$ (iterations), the pairs $Z^{(t)},Y^{(t)}$ and an execution of every PR call; iteration $t\ge1$ computes $Z^{(t+1)}$ (as in Lemma A.8), so a run ends with $(Z^{(k+1)},Y^{(k+1)})$. `heavier v P` is the bundle of $P$ more valuable for $v$ (the labelling $Z_1\succeq_iZ_2$ assumed w.l.o.g. on p. 32). For $i=j$ all unit bundles are empty since $E_{i,i}=\emptyset$.
-- source:
--   arXiv:2606.18665v1, Definition 2.2, pp. 7–8; Appendix A, pp. 29–34 (PDF equal)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-! # Unit bundles and their computation

arXiv:2606.18665v1, Definition 2.2 (pp. 7–8) and Appendix A (pp. 29–34): the Plaut–Roughgarden
(PR) local search, its modification for two bundles (Ashuri et al.), and Algorithm 5. Every
procedure is encoded by its transition relation; ties (which least bundle, which good) are left
open, so statements about an output hold for every resolution of the ties. -/

section PR

variable {G : Type*} [DecidableEq G]

/-! ## The PR algorithm on `k` bundles (p. 29) -/

/-- Bundle `j` is a least valuable bundle of `Y` for `v`. -/
def IsLeastBundle {k : ℕ} (v : Finset G → ℝ) (Y : Fin k → Finset G) (j : Fin k) : Prop :=
  ∀ r, v (Y j) ≤ v (Y r)

/-- p. 7: bundle `Y_j` is EFX-feasible for `v` in `Y`: holding `Y_j` one does not strongly envy
any bundle of `Y`. -/
def EFXFeasibleIn {k : ℕ} (v : Finset G → ℝ) (Y : Fin k → Finset G) (j : Fin k) : Prop :=
  ∀ r, ¬ StronglyEnviesBundle v (Y j) (Y r)

/-- One step of the PR algorithm (p. 29): `Y_j` is a least valuable bundle and is not
EFX-feasible, so some other bundle `Y_i` and good `g ∈ Y_i` have `v(Y_j) < v(Y_i \ g)`; the good
`g` is moved from `Y_i` to `Y_j`. -/
def PRStep {k : ℕ} (v : Finset G → ℝ) (Y Y' : Fin k → Finset G) : Prop :=
  ∃ j, IsLeastBundle v Y j ∧ ¬ EFXFeasibleIn v Y j ∧
    ∃ i, i ≠ j ∧ ∃ g ∈ Y i, v (Y j) < v ((Y i).erase g) ∧
      Y' = Function.update (Function.update Y i ((Y i).erase g)) j (insert g (Y j))

/-- The PR algorithm stops when a least valuable bundle is EFX-feasible. -/
def PRTerminal {k : ℕ} (v : Finset G → ℝ) (Y : Fin k → Finset G) : Prop :=
  ∃ j, IsLeastBundle v Y j ∧ EFXFeasibleIn v Y j

/-- `Y'` is a set of bundles returned by the PR algorithm on input `Y` with valuation `v`. -/
def PROutput {k : ℕ} (v : Finset G → ℝ) (Y Y' : Fin k → Finset G) : Prop :=
  Relation.ReflTransGen (PRStep v) Y Y' ∧ PRTerminal v Y'

/-! ## The modified PR algorithm on two bundles (p. 29) -/

/-- One step of the modified PR algorithm on the pair `(Y₁, Y₂)`: the lighter bundle `Y_j` is not
EFX-feasible against the other bundle `Y_i`; the good moved from `Y_i` to `Y_j` is a
`g ∈ argmax_{x ∈ Y_i} v(Y_i \ x)` (and then `v(Y_j) < v(Y_i \ g)`). Bundles keep their positions. -/
def ModPRStep (v : Finset G → ℝ) (P P' : Finset G × Finset G) : Prop :=
  (v P.1 ≤ v P.2 ∧ ∃ g ∈ P.2, (∀ x ∈ P.2, v (P.2.erase x) ≤ v (P.2.erase g)) ∧
      v P.1 < v (P.2.erase g) ∧ P' = (insert g P.1, P.2.erase g)) ∨
  (v P.2 ≤ v P.1 ∧ ∃ g ∈ P.1, (∀ x ∈ P.1, v (P.1.erase x) ≤ v (P.1.erase g)) ∧
      v P.2 < v (P.1.erase g) ∧ P' = (P.1.erase g, insert g P.2))

/-- The modified PR algorithm stops when both bundles are EFX-feasible. -/
def ModPRTerminal (v : Finset G → ℝ) (P : Finset G × Finset G) : Prop :=
  EFXFeasiblePair v P.1 P.2

/-- `σ 0, σ 1, …, σ len` is an execution of `len` steps of the modified PR algorithm (not
necessarily finished). -/
def ModPRExec (v : Finset G → ℝ) (σ : ℕ → Finset G × Finset G) (len : ℕ) : Prop :=
  ∀ s, s < len → ModPRStep v (σ s) (σ (s + 1))

/-- `PR(P.1, P.2, v) = Q` (p. 30): some finished execution of the modified PR algorithm on input
`P` returns `Q`. -/
def ModPR (v : Finset G → ℝ) (P Q : Finset G × Finset G) : Prop :=
  ∃ (σ : ℕ → Finset G × Finset G) (len : ℕ),
    σ 0 = P ∧ σ len = Q ∧ ModPRExec v σ len ∧ ModPRTerminal v Q

/-- `|v(P₁) − v(P₂)|`, the imbalance of the pair `P` for `v`. -/
def imbalance (v : Finset G → ℝ) (P : Finset G × Finset G) : ℝ :=
  |v P.1 - v P.2|

/-- The more valuable bundle of the pair `P` for `v` (the first one on a tie); this is the
labelling `P.1 ⪰ P.2` that p. 32 assumes "without loss of generality". -/
noncomputable def heavier (v : Finset G → ℝ) (P : Finset G × Finset G) : Finset G :=
  if v P.2 ≤ v P.1 then P.1 else P.2

end PR

/-! ## Algorithm 5: computing the unit bundles of `E_{i,j}` (p. 31)

Index `t` is the paper's counter. `(Z t, Y t)` is the pair computed with counter value `t`;
iteration `t` of the while loop (`t ≥ 1`) computes `Z (t+1) ← PR(Y t, v_i)` and then either breaks
with `Y (t+1) = Y t` (line 7) or sets `Y (t+1) ← PR(Z (t+1), v_j)`. A run with `k` iterations ends
with the pairs `(Z (k+1), Y (k+1))`. Each PR call is recorded together with an execution of it:
`zExec t` (length `zLen t`) is the execution producing `Z t` and `yExec t` (length `yLen t`) the one
producing `Y t`. -/

section Algorithm5

variable {G : Type*} [DecidableEq G]

/-- The record of an execution of Algorithm 5. -/
structure Alg5Trace (G : Type*) where
  /-- number of iterations of the while loop -/
  k : ℕ
  Z : ℕ → Finset G × Finset G
  Y : ℕ → Finset G × Finset G
  zExec : ℕ → ℕ → Finset G × Finset G
  zLen : ℕ → ℕ
  yExec : ℕ → ℕ → Finset G × Finset G
  yLen : ℕ → ℕ

/-- The execution `σ` of length `len` is a finished modified-PR run from `P` to `Q`. -/
def ModPRRun (v : Finset G → ℝ) (σ : ℕ → Finset G × Finset G) (len : ℕ)
    (P Q : Finset G × Finset G) : Prop :=
  σ 0 = P ∧ σ len = Q ∧ ModPRExec v σ len ∧ ModPRTerminal v Q

/-- Lines 1–3 and the first `k₀` iterations of the while loop (lines 4–10) of Algorithm 5 on the
goods `E` with valuations `vi`, `vj`, none of which broke: each tested the loop guard true, made
the PR call of line 6, found the test of line 7 false and made the PR call of line 10. -/
def Alg5Prefix (vi vj : Finset G → ℝ) (E : Finset G) (T : Alg5Trace G) (k₀ : ℕ) : Prop :=
  ModPRRun vi (T.zExec 1) (T.zLen 1) (E, ∅) (T.Z 1) ∧
  ModPRRun vj (T.yExec 1) (T.yLen 1) (T.Z 1) (T.Y 1) ∧
  ∀ t, 1 ≤ t → t ≤ k₀ →
    imbalance vi (T.Y t) < imbalance vi (T.Z t) ∧
    ModPRRun vi (T.zExec (t + 1)) (T.zLen (t + 1)) (T.Y t) (T.Z (t + 1)) ∧
    imbalance vj (T.Z (t + 1)) < imbalance vj (T.Y t) ∧
    ModPRRun vj (T.yExec (t + 1)) (T.yLen (t + 1)) (T.Z (t + 1)) (T.Y (t + 1))

/-- A complete (terminated) execution of Algorithm 5 with `T.k` iterations of the while loop:
iterations `1, …, k-1` did not break; iteration `k` (if `k ≥ 1`) either broke at line 9 or ended
with a false loop guard; with `k = 0` the guard is false at once. -/
def Alg5Run (vi vj : Finset G → ℝ) (E : Finset G) (T : Alg5Trace G) : Prop :=
  ModPRRun vi (T.zExec 1) (T.zLen 1) (E, ∅) (T.Z 1) ∧
  ModPRRun vj (T.yExec 1) (T.yLen 1) (T.Z 1) (T.Y 1) ∧
  (∀ t, 1 ≤ t → t ≤ T.k →
    imbalance vi (T.Y t) < imbalance vi (T.Z t) ∧
    ModPRRun vi (T.zExec (t + 1)) (T.zLen (t + 1)) (T.Y t) (T.Z (t + 1))) ∧
  (∀ t, 1 ≤ t → t < T.k →
    imbalance vj (T.Z (t + 1)) < imbalance vj (T.Y t) ∧
    ModPRRun vj (T.yExec (t + 1)) (T.yLen (t + 1)) (T.Z (t + 1)) (T.Y (t + 1))) ∧
  (T.k = 0 → ¬ imbalance vi (T.Y 1) < imbalance vi (T.Z 1)) ∧
  (1 ≤ T.k →
    (imbalance vj (T.Y T.k) ≤ imbalance vj (T.Z (T.k + 1)) ∧ T.Y (T.k + 1) = T.Y T.k) ∨
    (imbalance vj (T.Z (T.k + 1)) < imbalance vj (T.Y T.k) ∧
      ModPRRun vj (T.yExec (T.k + 1)) (T.yLen (T.k + 1)) (T.Z (T.k + 1)) (T.Y (T.k + 1)) ∧
      ¬ imbalance vi (T.Y (T.k + 1)) < imbalance vi (T.Z (T.k + 1))))

/-- Lines 11–12 of Algorithm 5: the returned bundles. `{a_{i,j}, b_{i,j}} = {Y₁, Y₂}` with
`a_{i,j} ⪰_i b_{i,j}`, and `{a_{j,i}, b_{j,i}} = {Z₁, Z₂}` with `a_{j,i} ⪰_j b_{j,i}`, for the
final pairs `Y = Y (k+1)`, `Z = Z (k+1)`. -/
def Alg5Output (vi vj : Finset G → ℝ) (T : Alg5Trace G)
    (aij bij aji bji : Finset G) : Prop :=
  ((aij, bij) = T.Y (T.k + 1) ∨ (bij, aij) = T.Y (T.k + 1)) ∧ vi bij ≤ vi aij ∧
  ((aji, bji) = T.Z (T.k + 1) ∨ (bji, aji) = T.Z (T.k + 1)) ∧ vj bji ≤ vj aji

/-- The cost of a partial execution of Algorithm 5 (lines 1–3 followed by `k₀` non-breaking
iterations): the number `k₀` of iterations plus the numbers of transfers of all PR calls made, i.e.
the calls producing `Z t` and `Y t` for `1 ≤ t ≤ k₀ + 1` (exactly the calls `Alg5Prefix` records). -/
def Alg5PrefixCost (T : Alg5Trace G) (k₀ : ℕ) : ℕ :=
  k₀ + ∑ t ∈ Finset.Icc 1 (k₀ + 1), (T.zLen t + T.yLen t)

end Algorithm5

/-! ## Unit bundles (Definition 2.2, pp. 7–8) -/

section UnitBundles

variable {n m : ℕ}

/-- **Definition 2.2.** A choice of unit bundles for every pair of agents. For each ordered pair
`(i, j)`, `a_{i,j} ⊔ b_{i,j} = E_{i,j}` is a partition of `E_{i,j}` in which both bundles are
EFX-feasible for agent `j` and `a_{i,j} ⪰_i b_{i,j}`; moreover the balance inequalities
`v_i(a_{i,j}) ≥ max(v_i(a_{j,i}), v_i(b_{j,i})) ≥ min(v_i(a_{j,i}), v_i(b_{j,i})) ≥ v_i(b_{i,j})`
hold (the second line of p. 8 is the same inequality with `i, j` exchanged). For `i = j` all
bundles are empty, since `E_{i,i} = ∅`. -/
structure UnitBundles (I : MultigraphInstance n m) where
  a : Fin n → Fin n → Finset (Fin m)
  b : Fin n → Fin n → Finset (Fin m)
  disjoint : ∀ i j, Disjoint (a i j) (b i j)
  cover : ∀ i j, a i j ∪ b i j = I.graph.Eij i j
  feasible : ∀ i j, EFXFeasiblePair (I.v j) (a i j) (b i j)
  a_ge_b : ∀ i j, I.v i (b i j) ≤ I.v i (a i j)
  balanced : ∀ i j,
    max (I.v i (a j i)) (I.v i (b j i)) ≤ I.v i (a i j) ∧
      I.v i (b i j) ≤ min (I.v i (a j i)) (I.v i (b j i))

variable {I : MultigraphInstance n m}

/-- `B` is a unit bundle: `B = a_{i,j}` or `B = b_{i,j}` for two distinct agents `i, j`. -/
def UnitBundles.IsUnit (U : UnitBundles I) (B : Finset (Fin m)) : Prop :=
  ∃ i j, i ≠ j ∧ (B = U.a i j ∨ B = U.b i j)

end UnitBundles

/-- **Polynomial-time construction (value-oracle model).** There is one algorithm `A`, fixed
before the instance, that receives the discrete input — the multigraph, the unit-bundle tables
`a_{i,j}`, `b_{i,j}` and an allocation `X` — and reads the valuations only through value queries
(`OracleProg`), and a polynomial `p`, such that on every cancelable instance `I`, unit bundles `U`
and allocation `X` satisfying `P`, the output `Y` satisfies `Q` and `A` makes at most `p(n + m)`
value queries. -/
def PolyTimeFrom
    (P : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop)
    (Q : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Alloc n m → Prop) :
    Prop :=
  ∃ (A : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → OracleProg n m (Alloc n m))
    (p : Polynomial ℕ),
    ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m),
      I.Cancelable → P n m I U X →
        Q n m I U X ((A n m I.graph U.a U.b X).eval I.v) ∧
          (A n m I.graph U.a U.b X).queries I.v ≤ p.eval (n + m)

/-- "Given `X` satisfying `P`, we can construct a complete EFX allocation in polynomial time":
`PolyTimeFrom` with output condition "complete EFX allocation". -/
def PolyTimeEFXFrom
    (P : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop) : Prop :=
  PolyTimeFrom P (fun _ _ I _ _ Y => IsCompleteEFX I.v Y)

end EFXMultigraph


