-- Prove2me | Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel
-- name    : QMAQCMASpecForr_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:22.648385+00:00
-- url     : https://prove2.me/theorems/61efa3f1-5ffa-5649-a81e-6a5b423093fc
-- title:
--   Quantum query algorithms with witness, $\mathsf{Sampler}^U(w,\Delta)$, $\mathsf{CumulativeSampler}^U$ and $U$-only guessers
-- statement:
--   - A **quantum query algorithm** on oracles of size $n$ acts on $\mathbb C^{\{0,1\}\times\{0,1\}^n\times W}$ (query register $|b,x\rangle$, finite workspace $W$): unitaries $V_0,\dots,V_T$ interleaved with $T$ phase-oracle gates $|b,x\rangle|z\rangle\mapsto(-1)^{b\cdot O(x)}|b,x\rangle|z\rangle$, each labelled as a query to $\mathcal O_S$ or $\mathcal O_U$; it accepts when the output qubit $b$ is measured as $1$ (Definition 5.1).
--   - With witness register $\mathrm{Wit}$ and ancilla $\mathrm{Anc}$ the initial vector is $|0,0^n\rangle|\varphi\rangle|0\dots0\rangle$; a classical witness $w\in\{0,1\}^q$ is the basis vector $|w\rangle$ (Definition 5.2). `SolvesSF` is the Section 6 standing assumption (completeness $2/3$ on pairs at least $59/100$-spectrally Forrelated, soundness $1/3$ on pairs at most $57/100$).
--   - $\mathsf{Sampler}^U(w,\Delta)$ (p. 29): pick $j$ uniformly among the $t$ $S$-queries, run with $\mathcal O_S$ replaced by $\mathcal O_\Delta$ up to that query, measure $(b,x,z)$, output $x$ if $x\notin\Delta$ and otherwise the alphabetically first string not in $\Delta$; `samplerDist` is its output distribution.
--   - $\mathsf{CumulativeSampler}^U$ (p. 31): uniform $w\in\{0,1\}^q$, $\Delta\leftarrow\emptyset$, then $v$ rounds of $\mathsf{Sampler}^U(w,\Delta)$ adding each output to $\Delta$; `cumSamplerSuccess` is the probability that every output lies in $S\setminus\Delta$ (so the $v$ samples are distinct elements of $S$).
--   - A **$U$-only guesser** (Theorem 9.1): all oracle gates query $U$, the final state is measured in the computational basis and mapped to $v$ guesses; `strongGuessProb` is the probability over $\mathsf{Strong}_\kappa$ that the guesses are pairwise distinct elements of $S$.
--
--   **Formalization Note** The interleaved unitaries are arbitrary (the paper places no restriction on them, p. 23); a finite workspace of any dimension embeds into qubits. The definitions of `samplerDist` and `cumSamplerSuccess` use only $A$, $U$, $w$ and $\Delta$ (no access to $S$), and each Sampler run executes at most the $t$ $U$-queries of $A$; intermediate measurements are explicit probabilities.
-- source:
--   arXiv:2511.09551v2, Definitions 5.1-5.2, p. 23; Section 6, pp. 28-31; Theorem 9.1, p. 41

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

/-!
The property-testing query model of Bostanci, Haferkamp, Nirkhe, Zhandry, *Separating QMA from
QCMA with a classical oracle* (arXiv:2511.09551v2): quantum query algorithms with witness and
phase-oracle access to two oracles `S, U : {0,1}^n → {0,1}` (Definitions 5.1–5.2, p. 23;
Section 6, pp. 28–29), the algorithms `Sampler^U(w, Δ)` (p. 29) and `CumulativeSampler^U`
(p. 31), and `U`-only algorithms that output `v` guesses (Theorem 9.1, p. 41).

A query algorithm acts on `ℂ^{{0,1} × {0,1}^n × W}`: the `(n+1)`-qubit query register `|b, x⟩`
and a finite workspace `W` (Definition 5.1: "intermediate unitaries may act on an arbitrary (but
finite) number of qubits"; a finite-dimensional workspace of any dimension embeds into qubits).
It applies arbitrary unitaries `V₀, …, V_T` interleaved with `T` phase-oracle gates
`|b, x⟩|z⟩ ↦ (−1)^{b·O(x)}|b, x⟩|z⟩`, each labelled as a query to `𝒪_S` or to `𝒪_U`, and accepts
when the measurement of the designated output qubit `b` gives `1`.
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- The register `{0,1} × {0,1}^n × W`: query bit `b`, query string `x`, workspace `z`. -/
abbrev Reg (n : ℕ) (W : Type) : Type := Bool × Cube n × W

/-- A **quantum query algorithm** on oracles of size `n` with workspace `W` (Definition 5.1):
`T` oracle gates, the `k`-th one querying `𝒪_U` if `toU k` and `𝒪_S` otherwise, interleaved with
the unitaries `V₀, …, V_T`. -/
structure QAlg (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Number of oracle gates. -/
  T : ℕ
  /-- `toU k = true`: the `k`-th oracle gate queries `U`; `false`: it queries `S`. -/
  toU : Fin T → Bool
  /-- The interleaved unitaries `V₀, …, V_T`. -/
  V : Fin (T + 1) → Matrix (Reg n W) (Reg n W) ℂ
  unitary : ∀ k, V k ∈ Matrix.unitaryGroup (Reg n W) ℂ

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The phase oracle `𝒪_f |b, x⟩|z⟩ = (−1)^{b·f(x)}|b, x⟩|z⟩` (eq. (17)). -/
noncomputable def phaseOracle (f : Cube n → Bool) : Matrix (Reg n W) (Reg n W) ℂ :=
  Matrix.diagonal fun r => if r.1 && f r.2.1 then -1 else 1

/-- The indicator oracle `x ↦ δ(x ∈ S)` of a set (Section 5.3). -/
def memF (S : Finset (Cube n)) : Cube n → Bool := fun x => decide (x ∈ S)

/-- The state of `A^{(S,U)}` on initial vector `ψ₀` immediately **before** the oracle gate with
index `k` (after `V_k`), for `k < T`; at `k = T` it is the final state `V_T 𝒪 ⋯ 𝒪 V₀ ψ₀`. -/
noncomputable def stateBefore (A : QAlg n W) (fS fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ) :
    ℕ → (Reg n W → ℂ)
  | 0 => A.V 0 *ᵥ ψ₀
  | k + 1 =>
    if h : k < A.T then
      A.V ⟨k + 1, by omega⟩ *ᵥ
        (phaseOracle (if A.toU ⟨k, h⟩ then fU else fS) *ᵥ stateBefore A fS fU ψ₀ k)
    else stateBefore A fS fU ψ₀ k

/-- The final state of `A^{(S,U)}` on `ψ₀`, before the output measurement. -/
noncomputable def finalState (A : QAlg n W) (fS fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ) :
    Reg n W → ℂ :=
  stateBefore A fS fU ψ₀ A.T

/-- The acceptance probability: the designated output qubit (the query bit `b`) is measured in the
computational basis and the algorithm accepts on outcome `1`. -/
noncomputable def acceptProb (A : QAlg n W) (fS fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ) : ℝ :=
  ∑ r : Reg n W, if r.1 then ‖finalState A fS fU ψ₀ r‖ ^ 2 else 0

/-- The number of queries to `𝒪_S`. -/
def numS (A : QAlg n W) : ℕ := (Finset.univ.filter fun k => A.toU k = false).card

/-- The number of queries to `𝒪_U`. -/
def numU (A : QAlg n W) : ℕ := (Finset.univ.filter fun k => A.toU k = true).card

/-- The initial vector `|0, 0^n⟩ ⊗ |φ⟩ ⊗ |0…0⟩` of an algorithm with witness register `Wit`
and ancilla register `Anc` (Definition 5.2; the ancilla basis state `default` is `|0…0⟩`). -/
noncomputable def initWit {Wit Anc : Type} [Inhabited Anc] (φ : Wit → ℂ) :
    Reg n (Wit × Anc) → ℂ :=
  fun r => if r.1 = false ∧ r.2.1 = zeroC n ∧ r.2.2.2 = default then φ r.2.2.1 else 0

/-- The computational-basis vector `|w⟩` (a classical witness, Definition 5.2). -/
noncomputable def basisW {Wit : Type} [DecidableEq Wit] (w : Wit) : Wit → ℂ :=
  fun w' => if w' = w then 1 else 0

/-- The all-zero initial vector `|0, 0^n⟩|0…0⟩` (no witness). -/
noncomputable def initZero [Inhabited W] : Reg n W → ℂ :=
  fun r => if r = (false, zeroC n, default) then 1 else 0

/-- `ℙ[A^{(S,U)}(w) accepts]` for a `q`-bit classical witness `w` and oracle sets `S, U`. -/
noncomputable def accC {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]
    (A : QAlg n ((Fin q → Bool) × Anc)) (S U : Finset (Cube n)) (w : Fin q → Bool) : ℝ :=
  acceptProb A (memF S) (memF U) (initWit (basisW w))

/-- The standing assumption of Section 6 (pp. 28–29) on a classical-witness algorithm `A`
(Definition 5.2) for spectral Forrelation on size-`n` instances: completeness (every pair at least
`59/100`-spectrally Forrelated has a witness accepted with probability `≥ 2/3`) and soundness
(for every pair at most `57/100`-spectrally Forrelated every witness is accepted with probability
`≤ 1/3`). -/
def SolvesSF {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]
    (A : QAlg n ((Fin q → Bool) × Anc)) : Prop :=
  ∀ S U : Finset (Cube n),
    ((59 : ℝ) / 100 ≤ SF S U → ∃ w, (2 : ℝ) / 3 ≤ accC A S U w) ∧
    (SF S U ≤ (57 : ℝ) / 100 → ∀ w, accC A S U w ≤ (1 : ℝ) / 3)

/-- `y` is the alphabetically first string not in `Δ`. -/
def IsFirstNotIn (Δ : Finset (Cube n)) (y : Cube n) : Prop :=
  y ∉ Δ ∧ ∀ z : Cube n, z ∉ Δ → lexKey y ≤ lexKey z

/-- The probability that measuring the prefix state `V_k 𝒪_Δ ⋯ 𝒪_Δ V₀|w, 0⟩` (the run with the
`S`-oracle replaced by `𝒪_Δ`, eq. (19), stopped before the oracle gate `k`) in the standard basis
gives query string `x`: `∑_{b, z} |⟨b, x, z| ψ⟩|²`. -/
noncomputable def prefixMass {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (U Δ : Finset (Cube n))
    (w : Fin q → Bool) (k : ℕ) (x : Cube n) : ℝ :=
  ∑ b : Bool, ∑ z : (Fin q → Bool) × Anc,
    ‖stateBefore A (memF Δ) (memF U) (initWit (basisW w)) k (b, x, z)‖ ^ 2

/-- The output distribution of **`Sampler^U(w, Δ)`** (p. 29): pick `j ∈ {0, …, t−1}` uniformly,
where `t` is the number of `S`-queries, run `A` with `𝒪_S` replaced by `𝒪_Δ` up to (not including)
the `j`-th `S`-query (`U`-queries are made to `U`), measure `(b, x, z)` in the standard basis, and
output `x` if `x ∉ Δ`, and otherwise the alphabetically first string not in `Δ`.
`samplerDist A U w Δ y` is the probability of output `y`; the definition uses `U`, `Δ`, `w` and
`A` only (no access to `S`). -/
noncomputable def samplerDist {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (U : Finset (Cube n))
    (w : Fin q → Bool) (Δ : Finset (Cube n)) (y : Cube n) : ℝ :=
  (1 / (numS A : ℝ)) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin A.T => A.toU k = false),
      (if y ∈ Δ then 0 else
        prefixMass A U Δ w k y +
          (if IsFirstNotIn Δ y then ∑ x ∈ Δ, prefixMass A U Δ w k x else 0))

/-- `ℙ[Sampler^U(w, Δ) ∈ S ∖ Δ]`. -/
noncomputable def samplerSuccess {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (S U : Finset (Cube n))
    (w : Fin q → Bool) (Δ : Finset (Cube n)) : ℝ :=
  ∑ y ∈ S \ Δ, samplerDist A U w Δ y

/-- The probability that `m` further rounds of `Sampler^U(w, ·)` with fresh randomness, starting
from the found set `Δ` and adding each output to it, all return elements of `S ∖ Δ`. -/
noncomputable def cumRounds {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (S U : Finset (Cube n))
    (w : Fin q → Bool) : ℕ → Finset (Cube n) → ℝ
  | 0, _ => 1
  | m + 1, Δ => ∑ y ∈ S \ Δ, samplerDist A U w Δ y * cumRounds A S U w m (insert y Δ)

/-- The probability that **`CumulativeSampler^U`** (p. 31) — sample a uniformly random
`w ∈ {0,1}^q`, set `Δ ← ∅`, and `v` times run `Sampler^U(w, Δ)` with fresh randomness and append
the output to `Δ` — produces `v` distinct samples from `S` (each output lies in `S` and outside
the earlier outputs). -/
noncomputable def cumSamplerSuccess {q : ℕ} {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    [Inhabited Anc] (A : QAlg n ((Fin q → Bool) × Anc)) (v : ℕ) (S U : Finset (Cube n)) : ℝ :=
  (1 / (2 : ℝ) ^ q) * ∑ w : Fin q → Bool, cumRounds A S U w v ∅

/-- A quantum algorithm that queries only the oracle `U` and then outputs `v` strings
(Theorem 9.1): a query algorithm all of whose oracle gates query `U`, started on
`|0, 0^n⟩|0…0⟩`, whose final state is measured in the computational basis, the outcome `r` being
mapped to the guesses `out r = (z₁, …, z_v)`. -/
structure UGuesser (n v : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  alg : QAlg n W
  onlyU : ∀ k, alg.toU k = true
  out : Reg n W → (Fin v → Cube n)

/-- The probability that a `U`-only guesser run on `U` outputs `v` pairwise distinct guesses
that all lie in `S` (the distinct elements of the tuple `s`). -/
noncomputable def guessSuccess {v : ℕ} [Inhabited W] (G : UGuesser n v W) {ℓ : ℕ}
    (s : Fin ℓ → Cube n) (U : Finset (Cube n)) : ℝ :=
  ∑ r : Reg n W,
    if Function.Injective (G.out r) ∧ ∀ i, G.out r i ∈ elems s then
      ‖finalState G.alg (fun _ => false) (memF U) initZero r‖ ^ 2
    else 0

/-- The probability, over `(S, U) ∼ Strong_κ` and the algorithm's randomness, that the `U`-only
guesser outputs `v` distinct elements of `S`. -/
noncomputable def strongGuessProb {v : ℕ} [Inhabited W] (κ : ℝ) (ℓ : ℕ) (G : UGuesser n v W) :
    ℝ :=
  ∑ s : Fin ℓ → Cube n, ∑ U : Finset (Cube n), strongWeight κ s U * guessSuccess G s U

end QMAQCMASpecForr


