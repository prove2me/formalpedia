-- Prove2me | Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel
-- name    : QAdviceGoodCodes_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:48.697127+00:00
-- url     : https://prove2.me/theorems/03789845-b86c-56ee-a9e1-610255bdc741
-- title:
--   Query algorithms with classical input, query mass, CISS deciders, the Guesser of Figure 2, and $M_{H,S}$, $\mathsf{SmallSet}_H$
-- statement:
--   - A **quantum query algorithm with classical input** $i$ (input string, witness or advice): unitaries $U_0,\dots,U_T$ interleaved with $T$ queries $|x,y,z\rangle\mapsto|x,y+f(x),z\rangle$ (XOR for Boolean oracles), started in $|x_0,0,(i,a_0)\rangle$, the final state measured and post-processed into an output; computationally unbounded. Its output probabilities, and the **query mass** $\sum_{x\in S}M_x(k)$ before the $k$-th query and $M_V$ for $V=[T]\times S$ (Definition 4.7).
--   - It **decides CISS at size $\lambda$** for a set $Good$ (Definition 6.1): every YES instance $O[H,\{0,1\}^\lambda\times\Sigma^q]$, $H\in Good$, has a witness accepted with probability $\ge2/3$; on every NO instance $O[H,E]$, $H\in Good$, $|E|\le2^\lambda/3$, every witness is accepted with probability $\le1/3$.
--   - **Guesser** (Figure 2): $w\leftarrow\{0,1\}^t$, $\Delta_0=\emptyset$; round $i$ samples $j\leftarrow\{0,\dots,Q-1\}$, computes the state before query $j+1$ with oracle $f_{\Delta_{i-1}}=\mathbb 1_{\Delta_{i-1}}$, measures the query register and adds the outcome. $\Pr[E_1\wedge\dots\wedge E_k\wedge G]$ for the events of the proof of Lemma 6.4 ($G$: $w$ good for $H$; $E_i$: round $i$ adds a new point of $R_{C_\lambda,H}$).
--   - **Proof of Lemma 7.1**: $M_{H,S}$, the query mass of $\mathcal A_1$ (sample $x$, run $\mathcal B(z_O,x)$) on the points where $O[H,S]$ and $O[H,E_\lambda]$ differ, in the run with oracle $O[H,S]$; $\mathsf{SmallSet}_H$: some $L_H$ with $|L_H|\le2^{\lambda/2}$ and $M_{H,L_H}\le1/(256p(\lambda)^2Q(\lambda))$.
-- source:
--   arXiv:2602.09385v2, Definitions 4.1 and 4.7, pp. 9-10; Definition 6.1, p. 20; proof of Lemma 6.4 and Figure 2, pp. 21-22; proof of Lemma 7.1, p. 24

import Mathlib
import Definitions.hex_21.hex_e1.Def_ClonableQMASep_Main_QueryModel
import Definitions.hex_3a.hex_3d.Def_QAdviceGoodCodes_Oracle

set_option autoImplicit false

/-!
Quantum query algorithms with a classical input (an input string, a classical witness or
classical advice), their output distribution and query mass (Definition 4.1, p. 9;
Definition 4.7, p. 10), algorithms deciding the code intersection subset size problem at size `λ`
(Definition 6.1, p. 20), the Guesser of Figure 2 (p. 22) with the events of the proof of
Lemma 6.4 (p. 21), and the objects `M_{H,S}` and `SmallSet_H` of the proof of Lemma 7.1 (p. 24),
all in arXiv:2602.09385v2.

The query model is the platform's published `ClonableQMASep.Main.QueryAlgo`: unitaries
`U_0, …, U_T` on `ℂ^{X × R × W}` interleaved with `T` queries `|x, y, z⟩ ↦ |x, y + f(x), z⟩`
(for a Boolean oracle `R = ZMod 2` and `+` is XOR), with `stepState` the state before each query
and `queryWeight` the weight of a state on a set of query inputs.
-/

namespace QAdviceGoodCodes

open ClonableQMASep.Main

/-- A **quantum query algorithm with classical input** `i ∈ I`: a `T`-query algorithm
(`ClonableQMASep.Main.QueryAlgo`) with workspace `I × Aux`, started in the basis state
`|x₀, 0, (i, a₀)⟩`, whose final state is measured in the standard basis and post-processed into
an output by `out` (measurements deferred; computation between queries is unrestricted, so the
algorithm is computationally unbounded). -/
structure InputQueryAlg (X R I Aux Out : Type) [Fintype X] [Fintype R] [Fintype I] [Fintype Aux]
    [DecidableEq X] [DecidableEq R] [DecidableEq I] [DecidableEq Aux] where
  alg : QueryAlgo X R (I × Aux)
  x₀ : X
  a₀ : Aux
  out : X × R × (I × Aux) → Out

namespace InputQueryAlg

variable {X R I Aux Out : Type} [Fintype X] [Fintype R] [Fintype I] [Fintype Aux]
  [DecidableEq X] [DecidableEq R] [DecidableEq I] [DecidableEq Aux] [AddCommGroup R]

/-- The initial basis state `|x₀, 0, (i, a₀)⟩`. -/
noncomputable def init (A : InputQueryAlg X R I Aux Out) (i : I) : X × R × (I × Aux) → ℂ :=
  fun p => if p = (A.x₀, 0, (i, A.a₀)) then 1 else 0

open Classical in
/-- `Pr[A^f(i) ∈ P]`: the probability that the output of `A` with oracle `f` on input `i`
satisfies `P`. -/
noncomputable def outProb (A : InputQueryAlg X R I Aux Out) (f : X → R) (i : I) (P : Out → Prop) :
    ℝ :=
  ∑ p, if P (A.out p) then Complex.normSq (stepState A.alg f (A.init i) A.alg.T p) else 0

/-- The query mass `∑_{x ∈ S} M_x(k+1)` of the points of `S` in the `(k+1)`-th query
(Definition 4.7, p. 10): the weight on query inputs in `S` of the state immediately before the
`(k+1)`-th query (`k < T`). -/
noncomputable def qmass (A : InputQueryAlg X R I Aux Out) (f : X → R) (i : I) (k : ℕ) (S : Set X) :
    ℝ :=
  queryWeight S (stepState A.alg f (A.init i) k)

/-- The total query mass `M_V` of `V = [T] × S` (Definition 4.7). -/
noncomputable def totalMass (A : InputQueryAlg X R I Aux Out) (f : X → R) (i : I) (S : Set X) : ℝ :=
  ∑ k ∈ Finset.range A.alg.T, A.qmass f i k S

end InputQueryAlg

/-- A Boolean oracle `O : X → {0,1}` as a query-model function into `ZMod 2` (queried by XOR). -/
def toZ2 {X : Type} (O : X → Bool) : X → ZMod 2 := fun x => if O x then 1 else 0

/-- A query algorithm with a classical witness `w ∈ {0,1}^t` and output bit **decides the code
intersection subset size problem at size `λ`** for a set `Good` of hash functions
(Definition 6.1, p. 20; thresholds `2/3`, `1/3` of Definition 4.3): every YES instance
`O[H, {0,1}^λ × Σ^q]`, `H ∈ Good`, has a witness accepted with probability `≥ 2/3`, and on every NO
instance `O[H, E]`, `H ∈ Good`, `|E| ≤ 2^λ/3`, every witness is accepted with probability `≤ 1/3`. -/
def DecidesCISS {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux] (Good : Set (Hash lam))
    (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool) : Prop :=
  (∀ H ∈ Good, ∃ w, (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true)) ∧
  (∀ H ∈ Good, ∀ E : Set (Xc lam), (E.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 → ∀ w,
    A.outProb (toZ2 (cissOracle lam H E)) w (· = true) ≤ (1 : ℝ) / 3)

open Classical in
/-- One round of the Guesser of Figure 2 (p. 22): with the current list `Δ`, sample
`j ← {0, …, T − 1}`, compute the state of `A` (witness `w`) immediately before its `(j+1)`-th
query with the oracle `f_Δ = 𝟙_Δ`, and measure the query register; this is the probability of the
outcome `pt`. -/
noncomputable def guessRound {X R I Aux Out : Type} [Fintype X] [Fintype R] [Fintype I]
    [Fintype Aux] [DecidableEq X] [DecidableEq R] [DecidableEq I] [DecidableEq Aux]
    [AddCommGroup R] [One R] (A : InputQueryAlg X R I Aux Out) (w : I) (Δ : Finset X) (pt : X) :
    ℝ :=
  (1 / (A.alg.T : ℝ)) * ∑ j ∈ Finset.range A.alg.T,
    A.qmass (fun x => if x ∈ Δ then 1 else 0) w j {pt}

/-- The probability that the first `k` rounds of the Guesser of Figure 2 (witness `w` fixed)
measure the points `ps 0, …, ps (k−1)` in this order: round `i` uses `Δ_{i} = {ps j : j < i}`. -/
noncomputable def guessW {X R I Aux Out : Type} [Fintype X] [Fintype R] [Fintype I] [Fintype Aux]
    [DecidableEq X] [DecidableEq R] [DecidableEq I] [DecidableEq Aux] [AddCommGroup R] [One R]
    (A : InputQueryAlg X R I Aux Out) (w : I) {k : ℕ} (ps : Fin k → X) : ℝ :=
  ∏ i : Fin k, guessRound A w ((Finset.univ.filter fun j : Fin k => j < i).image ps) (ps i)

open Classical in
/-- `Pr[E_1 ∧ ⋯ ∧ E_k ∧ G]` in the proof of Lemma 6.4 (p. 21) for the Guesser of Figure 2 run on
`A` with `w ← {0,1}^t` uniform: `G` is the event that `w` is a good witness for `H`
(accepted with probability `≥ 2/3` by `A^{O[H, {0,1}^λ × Σ^q]}`), and `E_i` the event that the
`i`-th round appends a point `(x, v) ∉ Δ_{i−1}` with `(x ‖ 0^{q−λ}, v) ∈ R_{C_λ,H}`. -/
noncomputable def guessEventPr {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool) (H : Hash lam) (k : ℕ) : ℝ :=
  ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ *
    (if (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true) then 1 else 0) *
    ∑ ps : Fin k → Xc lam, guessW A w ps *
      (if ∀ i : Fin k, ps i ∉ (Finset.univ.filter fun j : Fin k => j < i).image ps ∧
          (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H then 1 else 0)

/-- The points where `O[H, S]` and `O[H, E_λ]` differ, `E_λ = {0,1}^λ × Σ^q` (proof of Lemma 7.1,
p. 24). -/
def diffSet (lam : ℕ) (H : Hash lam) (S : Set (Xc lam)) : Set (Xc lam) :=
  {y | cissOracle lam H S y ≠ cissOracle lam H Set.univ y}

/-- `M_{H,S}` (proof of Lemma 7.1, p. 24): the query mass that `𝒜_1` places on the points where
`O[H, S]` and `O[H, E_λ]` differ, in the run of `𝒜_1` with oracle `O[H, S]`. Here
`𝒜_1(z_O)` samples `x ← {0,1}^λ` and runs `ℬ(z_O, x)`, so its query mass is the average over `x`
of the total query mass of `ℬ(z_O, x)`; `z_O` is the advice of the real oracle `O[H, E_λ]`. -/
noncomputable def massA1 {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (B : InputQueryAlg (Xc lam) (ZMod 2) ((Fin t → Bool) × (Fin lam → Bool)) Aux
      (Word (Fin (qOf lam)) lam (ZMod (qOf lam))))
    (z : (Xc lam → Bool) → (Fin t → Bool)) (H : Hash lam) (S : Set (Xc lam)) : ℝ :=
  ((2 : ℝ) ^ lam)⁻¹ * ∑ x : Fin lam → Bool,
    B.totalMass (toZ2 (cissOracle lam H S)) (z (cissOracle lam H Set.univ), x) (diffSet lam H S)

/-- `SmallSet_H` (proof of Lemma 7.1, p. 24): there is a list `L_H ⊆ {0,1}^λ × Σ^q` with
`|L_H| ≤ 2^{λ/2}` and `M_{H,L_H} ≤ 1/(256 p(λ)² Q(λ))`. -/
def SmallSet {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (B : InputQueryAlg (Xc lam) (ZMod 2) ((Fin t → Bool) × (Fin lam → Bool)) Aux
      (Word (Fin (qOf lam)) lam (ZMod (qOf lam))))
    (z : (Xc lam → Bool) → (Fin t → Bool)) (p Q : ℝ) (H : Hash lam) : Prop :=
  ∃ L : Finset (Xc lam), (L.card : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) / 2) ∧
    massA1 B z H ↑L ≤ 1 / (256 * p ^ 2 * Q)

end QAdviceGoodCodes


