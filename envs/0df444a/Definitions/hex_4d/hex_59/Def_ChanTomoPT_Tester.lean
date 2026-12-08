-- Prove2me | Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
-- name    : ChanTomoPT_Tester
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:25.819671+00:00
-- url     : https://prove2.me/theorems/4d597efa-1402-578b-94d7-0a9f785d2db5
-- title:
--   Parallel and sequential testers, outcome probabilities, learning, tomography and discrimination (Definitions 2.10, 2.11, Problem 2.12)
-- statement:
--   With $n$ queries, query $j$ has input $H_{A,j}=\mathbb C^{A}$ and output $H_{B,j}=\mathbb C^{B}$.
--
--   - $T\star C=\operatorname{tr}(T^{T}C)$ (Eq. (6)) and $C_{\mathcal E}^{\otimes n}$ on $\bigotimes_j(H_{A,j}\otimes H_{B,j})$.
--   - A **parallel tester** is $\{T_i\}$, $T_i\ge0$, $\sum_iT_i=\rho_A\otimes I_B$ with $\rho_A$ a density operator (Definition 2.10).
--   - A **sequential tester** is $\{T_i\}$, $T_i\ge0$, whose sum is a quantum $(n+1)$-comb on $(H_0,H_{A,1},H_{B,1},\dots,H_{A,n},H_{B,n},H_{n+1})$, $H_0\cong H_{n+1}\cong\mathbb C$ (Definition 2.11).
--   - The outcome probability is $p_i=T_i\star C_{\mathcal E}^{\otimes n}$.
--   - A tester with outcomes labelled by estimates **learns** a class to error $\varepsilon$ in a distance if, for every channel of the class, the estimate is within $\varepsilon$ with probability at least $2/3$; `succProb` is the probability of an event on the outcomes.
--   - `ParTomography` / `SeqTomography`: some parallel (resp. sequential) tester with $n$ queries learns the class (parallel: estimates satisfying a given predicate; sequential: arbitrary linear maps as estimates).
--   - The discrimination success of a finite set $N$ of isometries with uniform prior (Problem 2.12), and POVMs on $n$ copies of a state.
--
--   **Formalization Note** Outcome sets are arbitrary types; $\sum_iT_i$ is an unconditional sum (`HasSum`). The sequential tester's comb condition is written out from Eq. (5) with $H_0$, $H_{n+1}$ trivial.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Eq. (6) and Definition 2.10, p. 17; Definition 2.11 and Problem 2.12, p. 18; p. 3; Definition 3.2, p. 19

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi

open Matrix
open scoped ComplexOrder

namespace ChanTomoPT

/-!
# Parallel and sequential testers, outcome probabilities, learning and discrimination

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §2.3: Definition 2.10 and Eq. (6), p. 17;
Definition 2.11 and Problem 2.12, p. 18; the tomography task (§1, p. 3; proofs of Theorems
3.4–3.7, pp. 20–22).

The `j`-th query has input `H_{A,j} = ℂ^A` and output `H_{B,j} = ℂ^B`; a basis vector of
`⊗_{j=1}^n (H_{A,j} ⊗ H_{B,j})` is `x : Fin n → A × B` (query `j` is `x j`, input first).
Outcome sets are arbitrary types `ι`; `∑ᵢ Tᵢ` is an unconditional sum (`HasSum`, entrywise
convergence), finite testers being the case of a finite `ι`.
-/

/-- The link product with a full contraction, `T ⋆ C = tr(Tᵀ C) = ∑_{x,y} T_{xy} C_{xy}`
(Eq. (6), p. 17). -/
def pair {X : Type} [Fintype X] (T C : Matrix X X ℂ) : ℂ :=
  ∑ x, ∑ y, T x y * C x y

/-- `C_E^{⊗n}` on the tester's space `⊗_j (H_{A,j} ⊗ H_{B,j})`: the entry at `(x, y)` is
`∏_j (C_E)_{(b_j, a_j), (b'_j, a'_j)}` with `x j = (a_j, b_j)`, `y j = (a'_j, b'_j)` (the factors
of `C_E ∈ L(ℂ^B ⊗ ℂ^A)` reordered to the tester's input-first order). -/
noncomputable def choiPow {A B : Type} [DecidableEq A] (E : Superop A B) (n : ℕ) :
    Matrix (Fin n → A × B) (Fin n → A × B) ℂ :=
  Matrix.of fun x y => ∏ j, choi E ((x j).2, (x j).1) ((y j).2, (y j).1)

/-- **Parallel tester** (Definition 2.10, p. 17): operators `Tᵢ ⪰ 0` on
`⊗_{j=1}^n (H_{A,j} ⊗ H_{B,j})` with `∑ᵢ Tᵢ = ρ_A ⊗ I_B` for a density operator `ρ_A` on
`⊗_j H_{A,j}`. -/
def IsParTester {A B ι : Type} [Fintype A] [Fintype B] [DecidableEq B] {n : ℕ}
    (T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ) : Prop :=
  (∀ i, (T i).PosSemidef) ∧ ∃ ρA : Matrix (Fin n → A) (Fin n → A) ℂ, ρA.PosSemidef ∧
    ρA.trace = 1 ∧
    HasSum T (Matrix.of fun x y => ρA (fun j => (x j).1) (fun j => (y j).1) *
      (if (fun j => (x j).2) = (fun j => (y j).2) then 1 else 0))

/-- A parallel tester with `n` queries and outcome set `ι` (Definition 2.10, p. 17). -/
structure ParTester (A B : Type) [Fintype A] [Fintype B] [DecidableEq B] (n : ℕ) (ι : Type) where
  /-- the tester operators -/
  T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ
  isPar : IsParTester T

/-- The normalization of a sequential tester: `S` is a quantum `(n+1)`-comb on
`(H_0, H_{A,1}, H_{B,1}, …, H_{A,n}, H_{B,n}, H_{n+1})` with `H_0 ≅ H_{n+1} ≅ ℂ`
(Definitions 2.5 and 2.11, pp. 15, 18). Written out: `S ⪰ 0` and there are operators
`Ξ k = X^{(k+1)}` on `A_1 B_1 ⋯ A_k B_k A_{k+1}` with
* `S = I_{B_n} ⊗ Ξ (n−1)` (Eq. (5) for `j = n + 1`, `H_{n+1}` trivial);
* `tr_{A_{k+1}} Ξ k = I_{B_k} ⊗ Ξ (k−1)` for `1 ≤ k < n` (Eq. (5) for `j = k + 1`);
* `tr_{A_1} Ξ 0 = 1` (Eq. (5) for `j = 1`, `X^{(0)} = 1`, `H_0` trivial);
and `S = 1` when `n = 0`.

**Formalization Note.** Query `k` of `x : Fin n → A × B` is `x k`; `Fin.init` drops the last
query. The intermediate operators need not be positive (Definition 2.5 does not ask it). The
identity factors `I_{B_k}` are the indicators `[b_k(x) = b_k(y)]`. -/
def IsTesterComb {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    {n : ℕ} → Matrix (Fin n → A × B) (Fin n → A × B) ℂ → Prop
  | 0, S => S = 1
  | m + 1, S => S.PosSemidef ∧
      ∃ Ξ : (k : ℕ) → Matrix ((Fin k → A × B) × A) ((Fin k → A × B) × A) ℂ,
        (∀ x y : Fin (m + 1) → A × B,
          S x y = (if (x (Fin.last m)).2 = (y (Fin.last m)).2 then 1 else 0) *
            Ξ m (Fin.init x, (x (Fin.last m)).1) (Fin.init y, (y (Fin.last m)).1)) ∧
        (∀ k : ℕ, k + 1 ≤ m → ∀ v v' : Fin (k + 1) → A × B,
          ∑ a : A, Ξ (k + 1) (v, a) (v', a) =
            (if (v (Fin.last k)).2 = (v' (Fin.last k)).2 then 1 else 0) *
              Ξ k (Fin.init v, (v (Fin.last k)).1) (Fin.init v', (v' (Fin.last k)).1)) ∧
        (∀ v v' : Fin 0 → A × B, ∑ a : A, Ξ 0 (v, a) (v', a) = 1)

/-- **Sequential tester** with `n` queries and outcome set `ι` (Definition 2.11, p. 18): operators
`Tᵢ ⪰ 0` on `⊗_j (H_{A,j} ⊗ H_{B,j})` whose sum is a quantum `(n+1)`-comb on
`(H_0, H_{A,1}, H_{B,1}, …, H_{A,n}, H_{B,n}, H_{n+1})`, `H_0 ≅ H_{n+1} ≅ ℂ`. Every sequential,
adaptive, coherent query algorithm is one ([CDP09, BMQ22], p. 18). -/
structure SeqTester (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (n : ℕ) (ι : Type) where
  /-- the tester operators -/
  T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ
  psd : ∀ i, (T i).PosSemidef
  /-- the sum of the tester operators -/
  S : Matrix (Fin n → A × B) (Fin n → A × B) ℂ
  hasSum : HasSum T S
  comb : IsTesterComb S

/-- The probability `pᵢ = Tᵢ ⋆ C_E^{⊗n} = tr(Tᵢᵀ C_E^{⊗n})` of outcome `i` when the operators
`T` are applied to `n` queries of `E` (Eq. (6), p. 17; p. 18). The value is real for a channel;
the real part is taken. -/
noncomputable def outcomeProb {A B ι : Type} [Fintype A] [Fintype B] [DecidableEq A] {n : ℕ}
    (T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ) (E : Superop A B) (i : ι) : ℝ :=
  (pair (T i) (choiPow E n)).re

/-- **Learning to error `ε` with probability `≥ 2/3`** (the tomography task, p. 3, and the
estimation tasks `A_E = {F | dist(F, E) ≤ ε}` of the proofs of Theorems 3.4–3.7): the outcomes are
labelled by estimates `est i`, and for every `E` in the class `cls` the total probability of the
outcomes whose estimate is within `ε` of `E` is at least `2/3`.

**Formalization Note.** The probability of the event is `∑'ᵢ [dist(est i, E) ≤ ε] pᵢ`; for a
tester the family `pᵢ ≥ 0` is summable (its sum is `T ⋆ C_E^{⊗n} = 1`). The estimate type is
arbitrary (channels, isometries, density operators). -/
def Learns {A B ι Est : Type} [Fintype A] [Fintype B] [DecidableEq A] {n : ℕ}
    (T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ) (est : ι → Est)
    (dist : Est → Superop A B → ℝ) (cls : Set (Superop A B)) (ε : ℝ) : Prop :=
  ∀ E ∈ cls, (2 / 3 : ℝ) ≤ ∑' i, if dist (est i) E ≤ ε then outcomeProb T E i else 0

/-- The probability `∑'ᵢ [good i] pᵢ` that the outcome of the operators `T`, applied to `n`
queries of `E`, lies in the set `good` (an event on the outcomes; p. 19, Definition 3.2 and the
proof of Theorem 3.3). -/
noncomputable def succProb {A B ι : Type} [Fintype A] [Fintype B] [DecidableEq A] {n : ℕ}
    (T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ) (E : Superop A B) (good : Set ι) : ℝ :=
  ∑' i, good.indicator (outcomeProb T E) i

/-- **Parallel tomography with `n` queries** (pp. 3, 20–22): some parallel tester with `n` queries,
whose outcomes are labelled by estimates `est i` satisfying `estOK`, learns the class `cls` to
error `ε` in the distance `dist` with probability at least `2/3` (`Learns`). The outcome type is an
arbitrary type `ι`. -/
def ParTomography {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (cls : Set (Superop A B)) {Est : Type} (estOK : Est → Prop) (dist : Est → Superop A B → ℝ)
    (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (T : ParTester A B n ι) (est : ι → Est), (∀ i, estOK (est i)) ∧
    Learns T.T est dist cls ε

/-- **Sequential tomography with `n` queries** (pp. 3, 18, 63–65): some sequential tester
(Definition 2.11: adaptive, coherent, arbitrary outcome type) with `n` queries, whose outcomes are
labelled by arbitrary linear maps `est i`, learns the class `cls` to error `ε` in the distance
`dist` with probability at least `2/3`. The lower bounds of the paper say that this fails for
small `n`. -/
def SeqTomography {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (cls : Set (Superop A B)) (dist : Superop A B → Superop A B → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (T : SeqTester A B n ι) (est : ι → Superop A B), Learns T.T est dist cls ε

/-- The success probability of discriminating a finite set `N` of isometries `V : ℂ^A → ℂ^B`
(Problem 2.12, p. 18): `V ∈ N` is uniformly random, the tester makes `n` queries to `V(·)V†` and
guesses `g i` on outcome `i`; `P[success] = |N|⁻¹ ∑_{V∈N} ∑'ᵢ [g i = V] Tᵢ ⋆ |V⟩⟩⟨⟨V|^{⊗n}`.

**Formalization Note.** A tester `{T_V}_{V∈N}` labelled by `N` itself (p. 18) is the case
`ι = N`, `g = id`. -/
noncomputable def discrimSuccess {A B ι : Type} [Fintype A] [Fintype B] [DecidableEq A] {n : ℕ}
    (T : ι → Matrix (Fin n → A × B) (Fin n → A × B) ℂ) (N : Finset (Matrix B A ℂ))
    (g : ι → Matrix B A ℂ) : ℝ :=
  (1 / (N.card : ℝ)) * ∑ V ∈ N, ∑' i, if g i = V then outcomeProb T (isoChan V) i else 0

/-- A measurement (POVM) on `n` copies of a state on `ℂ^d` with outcome set `ι`: `Mᵢ ⪰ 0`,
`∑ᵢ Mᵢ = I` (used for state tomography, Corollary 1.4, p. 6). -/
structure StatePOVM (d n : ℕ) (ι : Type) where
  /-- the POVM elements -/
  M : ι → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ
  psd : ∀ i, (M i).PosSemidef
  hasSum : HasSum M 1

/-- `ρ^{⊗n}` on `(ℂ^d)^{⊗n}`. -/
def statePow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => ∏ j, ρ (x j) (y j)

/-- The probability `tr(Mᵢ ρ^{⊗n})` of outcome `i` on `n` samples of `ρ` (real part). -/
noncomputable def StatePOVM.prob {d n : ℕ} {ι : Type} (P : StatePOVM d n ι)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i : ι) : ℝ :=
  (Matrix.trace (P.M i * statePow ρ n)).re

end ChanTomoPT


