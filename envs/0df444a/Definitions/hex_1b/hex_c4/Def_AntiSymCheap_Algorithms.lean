-- Prove2me | Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms
-- name    : AntiSymCheap_Algorithms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:14.309115+00:00
-- url     : https://prove2.me/theorems/1bc418ac-59d2-5f4d-bbac-8972ae951e8c
-- title:
--   Algorithms 1, 2 and 3: the growth measurement and the two anti-symmetrization algorithms, as classical-quantum processes
-- statement:
--   **Algorithm 1** (register qudits $\ell_1,\dots,\ell_K$, tested qudit $j$, ancilla $\mathbb C^{K+1}$, $W$ any unitary with $W|0\rangle=(K+1)^{-1/2}\sum_i|i\rangle$): $U_A=|0\rangle\langle0|\otimes I-\sum_{i=1}^K|i\rangle\langle i|\otimes P_{(\ell_i,j)}$ (Eq. (11)). The success Kraus operator is $(\langle0|W^\dagger\otimes I)U_A(W|0\rangle\otimes I)$. The failure branch applies $U_A(W\otimes I)$ after the outcome $1-|0\rangle\langle0|$; the ancilla is then discarded, which gives one Kraus operator per ancilla basis state.
--
--   **Algorithm 2**: qudit $0$ starts the anti-symmetric register; the input qudits $1,\dots,n-1$ are tested in order while $k<d$. On success the tested qudit joins the register; on failure it is discarded.
--
--   **Algorithm 3** (confidence $\epsilon$, on a set $U$ of qudits): $\lceil |U|\,d\log(d/\epsilon)\rceil$ repetitions, natural log, from the register $\{\min U\}$. Each repetition chooses a candidate uniformly at random from $U\setminus S$ and applies Algorithm 1; on success the candidate joins $S$, on failure it returns to the candidates. A repetition is executed only while candidates remain and the algorithm has not stopped after a success with $k=d$.
--
--   **Formalization Note** The registers are sets of qudits of the fixed $n$-qudit space. A run is a classical-quantum state: for each content $S$ of the anti-symmetric register, the branch-summed unnormalized operator. The outcome-$k$ output is the reduced state on the register's qudits listed in increasing order, and its trace is the probability of outcome $k$. The register is anti-symmetric, so the order does not change the state. $U_A$ labels the ancilla states $1,\dots,K$ by the register qudits in increasing order. On the anti-symmetric inputs that arise, both branches are independent of this labelling (Theorem 3).
-- source:
--   arXiv:2610.06737v1, Algorithm 1, pp. 8-9, Eq. (11); Algorithm 2, pp. 11-12; Algorithm 3, p. 14

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic

/-!
# Algorithms 1-3: the growth measurement and two anti-symmetrization algorithms

arXiv:2610.06737v1, Algorithm 1 (pp. 8-9, Eq. (11)), Algorithm 2 (pp. 11-12),
Algorithm 3 (p. 14).

**Encoding.** The qudits are never created or destroyed by these algorithms: the registers
(anti-symmetric, input/candidates, discard) are sets of qudits of the fixed `n`-qudit space.
A run is therefore a classical-quantum state: for every possible content `S` of the
anti-symmetric register, the unnormalized (branch-summed) operator on all `n` qudits. The
algorithm's output is the reduced state on the qudits of the anti-symmetric register, which
`outputOn` lists in increasing order. (The output is anti-symmetric, so `P_σ X P_σ† = X` and
every ordering gives the same state.) Measurement outcomes and random choices are summed over
with their Born / uniform weights, so `Tr` of an output branch is its probability.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

/-- Algorithm 1, step 1 (p. 9): `W_K` is a unitary on the `(K+1)`-dimensional ancilla with
`W|0⟩ = (K+1)^{-1/2} Σ_{i=0}^{K} |i⟩`. -/
def IsUniformPrep (K : ℕ) (W : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup (Fin (K + 1)) ℂ ∧ ∀ i, W i 0 = ((Real.sqrt (K + 1) : ℝ) : ℂ)⁻¹

/-- A choice of such a unitary for every ancilla size (the algorithms use `W` with
`K = k` = the current size of the anti-symmetric register). -/
abbrev PrepFamily := (K : ℕ) → Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ

/-- Every member of the family is a valid choice. -/
def IsPrepFamily (W : PrepFamily) : Prop := ∀ K, IsUniformPrep K (W K)

/-- Eq. (11), p. 9: the block of `U_A = |0⟩⟨0| ⊗ I − Σ_{i=1}^K |i⟩⟨i| ⊗ P_{(i,K+1)}` on ancilla
basis state `|a⟩`, for the register qudits `lab 0, …, lab (K-1)` (the paper's `1, …, K`) and the
tested qudit `j` (the paper's `K+1`): `I` for `a = 0`, `−P_{(lab (a-1), j)}` otherwise. -/
def ctrlBlock (d : ℕ) {n K : ℕ} (lab : Fin K → Fin n) (j : Fin n) (a : Fin (K + 1)) : Op d n :=
  if h : a.val = 0 then 1
  else -transOp d n (lab ⟨a.val - 1, by have := a.isLt; omega⟩) j

/-- Algorithm 1, steps 1-3: the ancilla component `b` of `(W† ⊗ I) U_A (W ⊗ I)(|0⟩ ⊗ ·)`,
an operator on the `n` qudits: `Σ_e conj(W_{e b}) W_{e 0} U_A[e]`. -/
def growthBranch (d : ℕ) {n K : ℕ} (W : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)
    (lab : Fin K → Fin n) (j : Fin n) (b : Fin (K + 1)) : Op d n :=
  ∑ e, (star (W e b) * W e 0) • ctrlBlock d lab j e

/-- Algorithm 1, steps 4-5: the success Kraus operator (outcome `|0⟩⟨0|`; the ancilla is left in
`|0⟩` and dropped). -/
def growthSucc (d : ℕ) {n K : ℕ} (W : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)
    (lab : Fin K → Fin n) (j : Fin n) : Op d n :=
  growthBranch d W lab j 0

/-- Algorithm 1, steps 4 and 6: after outcome `1 − |0⟩⟨0|` the correction `U_A (W ⊗ I)` is
applied; the ancilla component `c` of the resulting vector is this operator applied to the
input. The ancilla is then discarded, so the failure branch has Kraus operators
`growthFail … c`, `c = 0, …, K`. -/
def growthFail (d : ℕ) {n K : ℕ} (W : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)
    (lab : Fin K → Fin n) (j : Fin n) (c : Fin (K + 1)) : Op d n :=
  ctrlBlock d lab j c * ∑ b ∈ Finset.univ.filter (fun b : Fin (K + 1) => b ≠ 0),
    W c b • growthBranch d W lab j b

/-- The register `S` listed in increasing order. -/
def regLab {n : ℕ} (S : Finset (Fin n)) : Fin S.card → Fin n :=
  fun i => ((S.orderIsoOfFin rfl) i : Fin n)

/-- Algorithm 1 run on the anti-symmetric register `S` and the tested qudit `j`, success branch,
as a map on (unnormalized) operators of all `n` qudits: `X ↦ K X K†`. -/
def succMap (d : ℕ) {n : ℕ} (W : PrepFamily) (S : Finset (Fin n)) (j : Fin n) (X : Op d n) :
    Op d n :=
  let K := growthSucc d (W S.card) (regLab S) j
  K * X * Kᴴ

/-- Algorithm 1 run on `S` and `j`, failure branch, ancilla traced out:
`X ↦ Σ_c F_c X F_c†`. -/
def failMap (d : ℕ) {n : ℕ} (W : PrepFamily) (S : Finset (Fin n)) (j : Fin n) (X : Op d n) :
    Op d n :=
  ∑ c, growthFail d (W S.card) (regLab S) j c * X * (growthFail d (W S.card) (regLab S) j c)ᴴ

/-- Algorithm 2, step 2 and Algorithm 3, step 2: the first qudit of the register set `U` (the
minimum of `U`) forms the initial anti-symmetric register. -/
def firstOf {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter fun i => ∀ j ∈ U, i ≤ j

/-- The initial classical-quantum state: anti-symmetric register `firstOf U`, operator `X`. -/
def initState {d n : ℕ} (U : Finset (Fin n)) (X : Op d n) : Finset (Fin n) → Op d n :=
  fun S => if S = firstOf U then X else 0

/-! ## Algorithm 2 (anti-symmetrization without copy re-use) -/

/-- Algorithm 2, step 3, one pass with the input qudit `t` at the head of the input register.
The loop body runs only while `k = |S| < d`; on success `t` joins the anti-symmetric register,
on failure it goes to the discard register (and is never used again). Once `k = d` the loop has
exited and the state is unchanged. -/
def alg2Step (d : ℕ) {n : ℕ} (W : PrepFamily) (t : Fin n) (Y : Finset (Fin n) → Op d n) :
    Finset (Fin n) → Op d n :=
  fun T => ∑ S, if S.card < d then
      (if T = insert t S then succMap d W S t (Y S) else 0) +
        (if T = S then failMap d W S t (Y S) else 0)
    else (if T = S then Y S else 0)

/-- Algorithm 2 on an `n`-qudit input `X` (for `X = ρ^{⊗n}`: `n` copies of `ρ`): qudit `0` is
the initial anti-symmetric register and qudits `1, …, n-1` form the input register, taken in
order. The classical-quantum state at the end. -/
def alg2Run (d : ℕ) {n : ℕ} (W : PrepFamily) (X : Op d n) : Finset (Fin n) → Op d n :=
  (List.finRange n).tail.foldl (fun Y t => alg2Step d W t Y) (initState Finset.univ X)

/-- Algorithm 2, step 4: the (unnormalized) output on outcome `k`, the state of the
anti-symmetric register when it holds `k` qudits. Its trace is the probability of outcome `k`. -/
def alg2Out (d : ℕ) {n : ℕ} (W : PrepFamily) (X : Op d n) (k : ℕ) : Op d k :=
  outputOn k (alg2Run d W X)

/-! ## Algorithm 3 (anti-symmetrization with copy re-use) -/

/-- Algorithm 3, step 3: the number of repetitions `⌈m d log(d/ϵ)⌉` for an input of `m` qudits
(natural logarithm). -/
def alg3Rounds (d m : ℕ) (ϵ : ℝ) : ℕ := ⌈(m : ℝ) * d * Real.log (d / ϵ)⌉₊

/-- Whether a further round of Algorithm 3, step 3 is executed when the anti-symmetric register
is `S` (candidates `U ∖ S`): the candidates register is non-empty, and the algorithm has not
jumped to step 4 after a success with `k = d` (a success always gives `k ≥ 2`, so the initial
`k = 1` never stops it). -/
def alg3Active (d : ℕ) {n : ℕ} (U S : Finset (Fin n)) : Prop :=
  (U \ S).Nonempty ∧ (S.card < d ∨ S.card = 1)

open Classical in
/-- Algorithm 3, step 3, one repetition on the qudit set `U`: a candidate `j ∈ U ∖ S` is chosen
uniformly at random and Algorithm 1 is applied to the register `S` and `j`; on success `j`
joins the register, on failure it returns to the candidates. -/
def alg3Step (d : ℕ) {n : ℕ} (W : PrepFamily) (U : Finset (Fin n))
    (Y : Finset (Fin n) → Op d n) : Finset (Fin n) → Op d n :=
  fun T => ∑ S, if alg3Active d U S then
      ∑ j ∈ U \ S, (((U \ S).card : ℂ)⁻¹) •
        ((if T = insert j S then succMap d W S j (Y S) else 0) +
          (if T = S then failMap d W S j (Y S) else 0))
    else (if T = S then Y S else 0)

/-- Algorithm 3 with confidence parameter `ϵ`, applied to the qudits `U` of an `n`-qudit state
`X` (the other qudits are untouched): `⌈|U| d log(d/ϵ)⌉` repetitions from the register
`firstOf U`. The classical-quantum state at the end, indexed by the final anti-symmetric
register (the candidates register is `U ∖ S`). -/
def alg3RunOn (d : ℕ) {n : ℕ} (W : PrepFamily) (U : Finset (Fin n)) (ϵ : ℝ) (X : Op d n) :
    Finset (Fin n) → Op d n :=
  (alg3Step d W U)^[alg3Rounds d U.card ϵ] (initState U X)

/-- Algorithm 3 on an `n`-qudit input `X` with confidence parameter `ϵ`: the (unnormalized)
output on outcome `k`, the state of the anti-symmetric register when it holds `k` qudits. -/
def alg3Out (d : ℕ) {n : ℕ} (W : PrepFamily) (ϵ : ℝ) (X : Op d n) (k : ℕ) : Op d k :=
  outputOn k (alg3RunOn d W Finset.univ ϵ X)

end AntiSymCheap


