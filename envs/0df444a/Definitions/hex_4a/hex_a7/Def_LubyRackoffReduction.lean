-- Prove2me | Definitions.hex_4a.hex_a7.Def_LubyRackoffReduction
-- name    : LubyRackoffReduction
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T00:14:41.551134+00:00
-- url     : https://prove2.me/theorems/4aa7a15a-458f-5b90-bfc9-11a708ff49ea
-- title:
--   The Luby–Rackoff hybrid reduction (explicit PRF distinguishers)
-- statement:
--   Explicit black-box reduction from a PRP distinguisher to PRF distinguishers, used to state the Luby–Rackoff PRF$\to$PRP theorem without an existential reduction. Throughout, $G$ is a finite abelian group with $N=|G|$, $F:K\to(G\to G)$ is a keyed family, and $\Psi(f_0,\dots,f_{k-1})$ is the $k$-round Feistel network of `Def_LubyRackoff` (round $f_0$ applied first).
--
--   **Oracle-algorithm combinators.** `bind` runs one oracle algorithm and then another on its output. `simulate h D` runs $D$ and answers each query $x'$ of $D$ by running the sub-algorithm $h(x')$ against the outer oracle. `steps` chains a list of such steps.
--
--   **Feistel evaluation with one oracle round.** For round functions $g_0,\dots,g_{k-1}$ and an index $i<k$, `fwdSim g i x` computes $\Psi(g_0,\dots,g_{i-1},O,g_{i+1},\dots,g_{k-1})(x)$ with exactly one oracle query $O(\cdot)$, made in round $i$. `invSim g i y` computes the inverse $\Psi(\dots,O,\dots)^{-1}(y)$ in the same way.
--
--   **The hybrid reduction.** The seed is $\omega=(\kappa,h)\in K^k\times(G\to G)^k$. The rounds are
--   $$g_j=\begin{cases}h_j & j<i,\\ \text{oracle} & j=i,\\ F_{\kappa_j} & j>i,\end{cases}$$
--   and `redRounds` stores $0$ in the unused slot $i$. The reduction $B_{i,\omega}$ (`prpRed F k D i ω`) runs $D$ and answers every forward query by `fwdSim` with these rounds. The version for forward and inverse queries (`sprpRed`) answers inverse queries by `invSim`. Each $B_{i,\omega}$ makes one oracle query per query of $D$ and uses $F$ only through evaluation.
--
--   **Seeded PRF advantage.** For $B:\Omega\to\mathrm{Dist}\,G\,G$ with $\Omega$ finite, $\omega$ uniform and independent of $\kappa$ and $f$,
--   $$\mathrm{Adv}^{\mathrm{prf}}_F(B)=\Bigl|\Pr_{\omega,\kappa}\bigl[B_\omega^{F_\kappa}=1\bigr]-\Pr_{\omega,f}\bigl[B_\omega^{f}=1\bigr]\Bigr|,$$
--   where $\kappa\sim U(K)$ and $f\sim U(G\to G)$ (`prfAdvR`).
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

/-!
# The Luby–Rackoff hybrid reduction

An explicit PRF distinguisher built from a PRP distinguisher `D`. It uses `D` as a black
box and evaluates the keyed family `F` itself for the rounds after the oracle round. Fixing the
reduction in the statement (instead of asserting that *some* PRF distinguisher exists)
prevents a reduction from hard-coding the keyed family `F`.
-/

namespace LubyRackoff

namespace OComp

variable {X Y X' Y' α β : Type}

/-- Sequential composition of oracle algorithms: run `c`, then `k` on its output. -/
def bind : OComp X Y α → (α → OComp X Y β) → OComp X Y β
  | ret a, k => k a
  | query x c, k => query x (fun y => bind (c y) k)

/-- Run `D`, answering each of its queries `x'` by running the sub-algorithm `h x'`. -/
def simulate (h : X' → OComp X Y Y') : OComp X' Y' α → OComp X Y α
  | ret a => ret a
  | query x' c => bind (h x') (fun y' => simulate h (c y'))

/-- Starting from `c`, apply the steps `op j` for `j` in the list `l`, in order. -/
def steps {ι : Type} (op : ι → α → OComp X Y α) (l : List ι) (c : OComp X Y α) : OComp X Y α :=
  l.foldl (fun acc j => bind acc (op j)) c

end OComp

variable {G : Type} [AddCommGroup G]

/-- Forward round `j` on block `y`; round `i` is computed by one oracle query
(the oracle plays the round function of round `i`). -/
def fwdOp {k : ℕ} (g : Fin k → G → G) (i j : Fin k) (y : G × G) : OComp G G (G × G) :=
  if j = i then OComp.query y.2 (fun v => OComp.ret (y.2, y.1 + v))
  else OComp.ret (round (g j) y)

/-- Inverse of round `j` on block `y`; round `i` is computed by one oracle query. -/
def invOp {k : ℕ} (g : Fin k → G → G) (i j : Fin k) (y : G × G) : OComp G G (G × G) :=
  if j = i then OComp.query y.1 (fun v => OComp.ret (y.2 - v, y.1))
  else OComp.ret ((round (g j)).symm y)

/-- Evaluate the `k`-round Feistel network forward on `x` (rounds `0, …, k-1`), using
`g j` for rounds `j ≠ i` and the oracle for round `i`. -/
def fwdSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (x : G × G) : OComp G G (G × G) :=
  OComp.steps (fwdOp g i) (List.finRange k) (OComp.ret x)

/-- Evaluate the inverse Feistel network on `y` (rounds `k-1, …, 0`), using `g j` for
rounds `j ≠ i` and the oracle for round `i`. -/
def invSim {k : ℕ} (g : Fin k → G → G) (i : Fin k) (y : G × G) : OComp G G (G × G) :=
  OComp.steps (invOp g i) (List.finRange k).reverse (OComp.ret y)

/-- Round functions used by the `i`-th hybrid reduction with seed `ω = (keys, functions)`:
round `j < i` is the random function `ω.2 j`, round `j > i` is `F (ω.1 j)`, and round `i`
(answered by the oracle) is blanked to `0` here. -/
def redRounds {K : Type} (F : K → G → G) (k : ℕ) (i : Fin k)
    (ω : (Fin k → K) × (Fin k → G → G)) : Fin k → G → G :=
  Function.update (fun j => if (j : ℕ) < (i : ℕ) then ω.2 j else F (ω.1 j)) i (fun _ => 0)

/-- The `i`-th hybrid reduction for forward-only `D`, with seed `ω`: run `D` and answer each
query by the Feistel network with rounds `redRounds F k i ω`, round `i` asked to the oracle. -/
def prpRed {K : Type} (F : K → G → G) (k : ℕ) (D : Dist (G × G) (G × G)) (i : Fin k)
    (ω : (Fin k → K) × (Fin k → G → G)) : Dist G G :=
  OComp.simulate (fwdSim (redRounds F k i ω) i) D

/-- As `prpRed`, for `D` making forward (`inl`) and inverse (`inr`) queries. -/
def sprpRed {K : Type} (F : K → G → G) (k : ℕ) (D : Dist ((G × G) ⊕ (G × G)) (G × G))
    (i : Fin k) (ω : (Fin k → K) × (Fin k → G → G)) : Dist G G :=
  OComp.simulate (fun x => Sum.elim (fwdSim (redRounds F k i ω) i)
    (invSim (redRounds F k i ω) i) x) D

/-- PRF advantage of a seeded (randomized) distinguisher `B : Ω → Dist G G`, with the seed
`ω` uniform and independent of the key `κ` (real world) or the function `f` (ideal world):
`|Pr_{ω,κ}[B ω ^ (F κ) = 1] - Pr_{ω,f}[B ω ^ f = 1]|`. -/
noncomputable def prfAdvR [Fintype G] [DecidableEq G] {K Ω : Type} [Fintype K] [Fintype Ω] (F : K → G → G)
    (B : Ω → Dist G G) : ℝ :=
  |prob (fun p : Ω × K => (B p.1).eval (F p.2) = true)
    - prob (fun p : Ω × (G → G) => (B p.1).eval p.2 = true)|

end LubyRackoff


