-- Prove2me | Definitions.hex_6b.hex_d6.Def_PauliPureTomo_estimate
-- name    : PauliPureTomo_estimate
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:18.071479+00:00
-- url     : https://prove2.me/theorems/6bd64592-6f3a-518e-bbf0-7cfd68bf57b0
-- title:
--   Algorithms 1–2 (Build-Measurement-Set, Tomography-From-Measurements)
-- statement:
--   Algorithms 1 and 2 (p. 12), with the declared repairs listed below. Let $P_{\ell,\varepsilon'}$ be the list (multiset) of Pauli queries that Find-Coeffs uses on a $2^{n-\ell}$-dimensional state at accuracy $\varepsilon'$, and $C$ the constant of Algorithm 1.
--
--   **Algorithm 1**: for $\ell=n-1,\dots,0$, every $\varepsilon'\in E$ and every $P\in P_{\ell,\varepsilon'}$, add $\lfloor C(\varepsilon'/\varepsilon)2^{\ell}n^2\rfloor$ copies of the pair $(\ell,P)$ to the measurement list $\mathcal M$ (the floor gives grid values below the printed range no copies, so the repaired grid does not raise the measurement count). The pair $(\ell,P)$ is measured on a fresh copy of $|\psi\rangle$ in the product basis $Z^{\otimes\ell}\otimes P$ (a letter $I$ is measured in $Z$); its outcome is labelled $(\ell,x,P,\pm1)$ with $x$ the first $\ell$ outcome bits and $\pm1$ the product of the outcomes on the support of $P$.
--
--   **Algorithm 2**: the leaves ($\ell=n$) are the 0-qubit state $1$; for $\ell=n-1,\dots,0$ and every $x\in\{0,1\}^{\ell}$, take the first $\varepsilon'\in E$ in increasing order such that every $P\in P_{\ell,\varepsilon'}$ has at least as many outcomes labelled $(\ell,x,P,\cdot)$ as its multiplicity; run Find-Coeffs$(|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle,\varepsilon')$ with the $r$-th such outcome answering the $r$-th occurrence of $P$, obtaining $(\hat\alpha_{x0},\hat\alpha_{x1})$, or set $(\hat\alpha_{x0},\hat\alpha_{x1})=(1,0)$ when no $\varepsilon'$ qualifies; then $|\hat\psi_x\rangle=\hat\alpha_{x0}|0\rangle|\hat\psi_{x0}\rangle+\hat\alpha_{x1}|1\rangle|\hat\psi_{x1}\rangle$. The output is $|\hat\psi_\emptyset\rangle$.
--
--   **Declared repairs.** (1) *Grid*: the paper's $E=\{\varepsilon,2\varepsilon,\dots,1\}$ never reaches $0.01\varepsilon_x$ (at the root $\varepsilon_\emptyset=\varepsilon$), so $E=\{2^{-i}:0\le i\le\lceil\log_2(100\cdot2^n/\varepsilon)\rceil\}$. (2) *Control flow*: as printed, `return Fail` sits inside the loop over $\varepsilon'$ and fires at the first $\varepsilon'$ without data; the repair runs Find-Coeffs at the first qualifying $\varepsilon'$ and defaults to $(1,0)$. (3) *Leaves*: initialised to $1$, as the base case of Lemma 12 assumes. (4) *Multiset*: "the first outcome if there are multiple" is read as one distinct outcome per occurrence of a query.
--
--   **Formalization Note** Nodes are indexed by the number $k=n-\ell$ of remaining qubits, and $P_{\ell,\varepsilon'}$ is an arbitrary family `Q k ε'` (it may come from a random draw made before measuring). Find-Coeffs is an arbitrary function `FC m φ₀ φ₁ ε' answers` (its internal randomness folded in).
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Algorithms 1–2, p. 12; constant C, p. 11

import Mathlib
import Definitions.hex_73.hex_15.Def_PauliPureTomo_condState
import Definitions.hex_2b.hex_48.Def_PauliPureTomo_basisWeight

/-!
# Algorithms 1 and 2: Build-Measurement-Set and Tomography-From-Measurements

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, Algorithms 1 and 2 (p. 12), with the
declared repairs (see the mission notes):

* the accuracy grid `E` reaches below `0.01 · ε 2^{−n}`: `E = {2^{−i} : 0 ≤ i ≤ I}`,
  `I = ⌈log₂(100 · 2^n / ε)⌉` (as printed, `E = {ε, 2ε, …, 1}` never reaches `0.01 ε_x`);
* Algorithm 2 runs Find-Coeffs at the FIRST `ε′ ∈ E` (increasing order) whose if-condition holds;
  if none holds it sets `(α̂_{x0}, α̂_{x1}) = (1, 0)` instead of returning `Fail` inside the loop;
* the leaves (`ℓ = n`) are initialised to the 0-qubit state `1`;
* the query list of Find-Coeffs is a multiset; the `r`-th occurrence of `P` receives the
  `r`-th outcome labelled `(ℓ, x, P, ·)`, and the if-condition asks for at least as many such
  outcomes as the multiplicity of `P`.

Nodes are indexed by the number `k = n − ℓ` of remaining qubits. `Q k ε′ = P_{ℓ,ε′}` is the
list of Pauli queries Find-Coeffs uses on a `2^k`-dimensional state at accuracy `ε′` (any list;
it may come from a random draw made before measuring). A measurement pair `⟨k, P⟩` stands for
`(ℓ, P)`: the first `ℓ` qubits are measured in the computational basis (`Z`) and the last `k`
in the Pauli product basis of `P` (letter `I` measured in `Z`); the outcome is labelled with the
prefix `x` (the first `ℓ` outcome bits) and the `±1` outcome of `P` (the parity of the outcome
bits on the support of `P`). `FC m φ₀ φ₁ ε′ answers` is any Find-Coeffs implementation (children
on `m` qubits, node on `m+1` qubits); its internal randomness is part of the function.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing

/-- `Q k ε′ = P_{n−k, ε′}`: the Pauli queries of Find-Coeffs on `k` qubits at accuracy `ε′`. -/
abbrev QueryFamily := (k : ℕ) → ℝ → List (Pauli k)

/-- A Find-Coeffs implementation: child estimates on `m` qubits, accuracy, answers ↦ `(α̂₀, α̂₁)`. -/
abbrev FindCoeffs := (m : ℕ) → Vec m → Vec m → ℝ → List Bool → ℂ × ℂ

/-- `I = ⌈log₂(100 · 2^n / ε)⌉`. -/
def epsIndexMax (n : ℕ) (ε : ℝ) : ℕ := ⌈Real.logb 2 (100 * 2 ^ n / ε)⌉₊

/-- The repaired grid `E = {2^{−I}, …, 1/2, 1}`, in increasing order. -/
def epsGrid (n : ℕ) (ε : ℝ) : List ℝ :=
  (List.range (epsIndexMax n ε + 1)).reverse.map fun i => ((1 : ℝ) / 2) ^ i

/-- Line 7 of Algorithm 1: `⌊C (ε′/ε) 2^ℓ n²⌋` copies per query, `ℓ = n − k`. The floor makes
the grid values below the printed range (`ε′ < ε / (C 2^ℓ n²)`) cost no copies, so the repaired
grid does not raise the total number of measurements; on the printed range `ε′ ≥ ε` the count
is `≥ C n²` and rounding is immaterial. -/
def copiesPer (C : ℝ) (n : ℕ) (ε ε' : ℝ) (k : ℕ) : ℕ :=
  ⌊C * (ε' / ε) * 2 ^ (n - k) * (n : ℝ) ^ 2⌋₊

/-- A measurement pair `⟨k, P⟩ = (ℓ, P)` with `ℓ = n − k`. -/
abbrev MPair := Σ k : ℕ, Pauli k

/-- Algorithm 1 (Build-Measurement-Set), with the repaired grid. -/
def buildMeasurementSet (Q : QueryFamily) (C : ℝ) (n : ℕ) (ε : ℝ) : List MPair :=
  (List.range n).flatMap fun i =>
    (epsGrid n ε).flatMap fun ε' =>
      (Q (i + 1) ε').flatMap fun P => List.replicate (copiesPer C n ε ε' (i + 1)) ⟨i + 1, P⟩

/-- The basis letter used for a Pauli letter (`I ↦ Z, X ↦ X, Y ↦ Y, Z ↦ Z`). -/
def pauliToBasis (p : Fin 4) : Fin 3 := if p = 1 then 0 else if p = 2 then 1 else 2

/-- The product basis realizing the pair `⟨k, P⟩`: `Z` on the first `n − k` qubits, `P` on the
last `k`. -/
def pairBasis (n : ℕ) (q : MPair) : PBasis n :=
  fun i => if h : i.val < n - q.1 then 2 else pauliToBasis (q.2 ⟨i.val - (n - q.1), by omega⟩)

/-- The prefix `x ∈ {0,1}^{n−k}` of an outcome string. -/
def prefixBits {n : ℕ} (k : ℕ) (s : Qubits n) : Fin (n - k) → Bool :=
  fun i => s ⟨i.val, by omega⟩

/-- The `±1` outcome of `P` (as a bit): the parity of the outcome bits on the support of `P`
among the last `k` qubits. -/
def pauliBit {n k : ℕ} (P : Pauli k) (s : Qubits n) : Bool :=
  (List.finRange k).foldl (fun acc j =>
    if P j ≠ 0 then xor acc (if h : n - k + j.val < n then s ⟨n - k + j.val, h⟩ else false)
    else acc) false

/-- The outcomes labelled `(ℓ, x, P, ·)`, in the order of the measurement list. -/
def labeled {n : ℕ} (M : List MPair) (o : Fin M.length → Qubits n) (k : ℕ)
    (x : Fin (n - k) → Bool) (P : Pauli k) : List Bool := by
  classical
  exact (List.finRange M.length).filterMap fun i =>
    if M.get i = ⟨k, P⟩ ∧ prefixBits k (o i) = x then some (pauliBit P (o i)) else none

/-- Line 7 of Algorithm 2 (multiset reading): every query `P ∈ P_{ℓ,ε′}` has at least as many
outcomes labelled `(ℓ, x, P, ·)` as its multiplicity. -/
def Ready {n : ℕ} (M : List MPair) (o : Fin M.length → Qubits n) (Q : QueryFamily) (k : ℕ)
    (x : Fin (n - k) → Bool) (ε' : ℝ) : Prop :=
  ∀ P ∈ Q k ε', (Q k ε').count P ≤ (labeled M o k x P).length

/-- The answers handed to Find-Coeffs: the `r`-th occurrence of `P` gets the `r`-th outcome. -/
def answers {n : ℕ} (M : List MPair) (o : Fin M.length → Qubits n) (Q : QueryFamily) (k : ℕ)
    (x : Fin (n - k) → Bool) (ε' : ℝ) : List Bool :=
  (List.finRange (Q k ε').length).map fun i =>
    (labeled M o k x ((Q k ε').get i)).getD (((Q k ε').take i.val).count ((Q k ε').get i)) false

/-- The first `ε′ ∈ E` (increasing order) at which the condition of line 7 holds. -/
def firstReady {n : ℕ} (M : List MPair) (o : Fin M.length → Qubits n) (Q : QueryFamily)
    (ε : ℝ) (k : ℕ) (x : Fin (n - k) → Bool) : Option ℝ := by
  classical
  exact (epsGrid n ε).find? fun ε' => decide (Ready M o Q k x ε')

/-- The child prefix `x b` of a node with `k + 1` remaining qubits. -/
def childPrefix {n k : ℕ} (x : Fin (n - (k + 1)) → Bool) (b : Bool) : Fin (n - k) → Bool :=
  fun i => if h : i.val < n - (k + 1) then x ⟨i.val, h⟩ else b

/-- The coefficients Algorithm 2 uses at a node with `k + 1` remaining qubits. -/
def nodeCoeffs {n : ℕ} (FC : FindCoeffs) (Q : QueryFamily) (ε : ℝ) (M : List MPair)
    (o : Fin M.length → Qubits n) (k : ℕ) (x : Fin (n - (k + 1)) → Bool) (φ₀ φ₁ : Vec k) :
    ℂ × ℂ :=
  match firstReady M o Q ε (k + 1) x with
  | some ε' => FC k φ₀ φ₁ ε' (answers M o Q (k + 1) x ε')
  | none => (1, 0)

/-- Algorithm 2 (Tomography-From-Measurements): the estimate `|ψ̂_x⟩` of the node `x` with `k`
remaining qubits; the root (`k = n`, empty prefix) is the output `|ψ̂⟩`. -/
def estimate {n : ℕ} (FC : FindCoeffs) (Q : QueryFamily) (ε : ℝ) (M : List MPair)
    (o : Fin M.length → Qubits n) : (k : ℕ) → (Fin (n - k) → Bool) → Vec k
  | 0, _ => fun _ => 1
  | k + 1, x =>
      let φ₀ := estimate FC Q ε M o k (childPrefix x false)
      let φ₁ := estimate FC Q ε M o k (childPrefix x true)
      let a := nodeCoeffs FC Q ε M o k x φ₀ φ₁
      glue a.1 a.2 φ₀ φ₁

/-- The probability of the outcome record `o` when every pair of `M` is measured on a fresh copy
of `ψ`. -/
def recordWeight {n : ℕ} (ψ : Vec n) (M : List MPair) (o : Fin M.length → Qubits n) : ℝ :=
  ∏ i, basisWeight ψ (pairBasis n (M.get i)) (o i)

/-- The probability of an event about the outcome record. -/
def recordProb {n : ℕ} (ψ : Vec n) (M : List MPair) (E : (Fin M.length → Qubits n) → Prop) :
    ℝ := by
  classical
  exact ∑ o, recordWeight ψ M o * if E o then 1 else 0

end PauliPureTomo


