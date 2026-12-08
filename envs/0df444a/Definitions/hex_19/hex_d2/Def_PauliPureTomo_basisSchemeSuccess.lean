-- Prove2me | Definitions.hex_19.hex_d2.Def_PauliPureTomo_basisSchemeSuccess
-- name    : PauliPureTomo_basisSchemeSuccess
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:12.916689+00:00
-- url     : https://prove2.me/theorems/19d24398-1e7e-52fe-90e2-1a2cd1e496af
-- title:
--   Nonadaptive Pauli-measurement algorithms on the randomized real RAM
-- statement:
--   This fixes how the algorithmic statements (Theorem 10, Theorem 16, Lemma 5) are read. **Cost model.** The paper fixes none. Running times are counted on the published randomized real RAM `MatMulTimeLP` (unit-cost real arithmetic, square roots, comparisons, indirect addressing, and one fresh uniform draw on $[0,1]$ per step; a program counter past the end halts). The running time `haltTime` is the number of executed instructions, and every time bound is worst case over the random tape.
--
--   A **nonadaptive classical-quantum algorithm** is a pair of programs.
--
--   1. The **chooser** runs on the parameters only (e.g. $[n,\varepsilon,\delta]$) and writes, after its input, a number $M$ and then $M$ letter strings of length $n$: Pauli product bases in $\{X,Y,Z\}^n$ (letters $0,1,2$) or Pauli observables in $\{I,X,Y,Z\}^n$ (letters $0,1,2,3$). Cells are read as $\lfloor\cdot\rfloor_+$ for $M$ and as the nearest letter for letters.
--   2. Each chosen measurement is applied to a **fresh copy** of the unknown state, independently, with the outcome laws of the measurement module.
--   3. The **post-processor** runs, with a fresh tape, on the parameters, classical side input (e.g. an amplitude list), $M$, the letters and the outcome signs $\pm1$, and its output is read from the cells after its input.
--
--   The chooser sees only the parameters, so the law of the measurement list depends only on them and no measurement depends on an outcome. The **success probability** of an output property is the (lower) integral over both tapes of the outcome-weighted indicator of that property. Amplitude lists hold $\operatorname{Re}\psi_z,\operatorname{Im}\psi_z$ in the order of the index $\sum_j z_j2^{n-1-j}$ (first qubit most significant); an output vector is read the same way.
--
--   **Formalization Note** The lower Lebesgue integral needs no measurability hypothesis, and a lower bound on it is a lower bound on the probability of the event. Time bounds are imposed on every tape and every outcome record, which is the worst-case reading.
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Theorem 10, p. 12; footnote 3, p. 2; Definition 13, p. 14; Theorem 16, p. 15; Lemma 5, p. 8

import Mathlib
import Definitions.hex_2b.hex_48.Def_PauliPureTomo_basisWeight
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM

/-!
# Classical-quantum algorithms with nonadaptive Pauli measurements, on the randomized real RAM

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2: the measurement model of Theorem 10
(p. 12, footnote 3 p. 2), Definition 13 (p. 14), and the running-time clauses of Theorems 10
and 16 and Lemma 5. The paper fixes no classical cost model; we use the published randomized
real RAM `MatMulTimeLP` (unit-cost real arithmetic, comparisons, indirect addressing and a fresh
uniform draw per step; running time `haltTime` = number of executed instructions, worst case
over the tape).

A nonadaptive classical-quantum algorithm is a pair of RAM programs:
1. the *chooser* runs on the parameters only (e.g. `[n, ε, δ]`) and writes, after its input,
   the number `M` of measurements followed by `M` letter strings of length `n` (Pauli product
   bases with letters `0,1,2 = X,Y,Z`, or Pauli observables with letters `0,1,2,3 = I,X,Y,Z`);
   real cells are decoded by `decodeNat` (`⌊·⌋₊`) and `decodeLetter` (nearest letter, clipped);
2. each chosen measurement is performed on a fresh copy of the unknown state (the outcome law is
   `basisWeight` for bases and `obsWeight` for observables, independently across copies);
3. the *post-processor* runs on `params ++ aux ++ [M] ++ letters ++ outcome signs` (`aux` is
   classical side input, e.g. a list of amplitudes) with a fresh tape, and its output is read
   from the cells after its input.

Since the chooser sees only the parameters, the law of the measurement list depends only on
them, and no measurement depends on an outcome (nonadaptivity). The success probability is
the lower Lebesgue integral over both tapes of the outcome-weighted indicator of a good output
(a lower bound on it is a lower bound on the probability of the good event).

Amplitude lists: basis string `z` has index `toIndex z = Σ_j z_j 2^{n-1-j}` (first qubit most
significant) and the list holds `Re, Im` of the amplitudes in index order.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory
noncomputable section

namespace PauliPureTomo

open LindbladTolerant.Testing MatMulTimeLP

/-- Output cell `j` of the run of `P` on `input` after `T` steps on tape `ω`. -/
def outCell (P : Program) (input : List ℝ) (T : ℕ) (ω : Tape) (j : ℕ) : ℝ :=
  (stateAt P input ω T).R (input.length + j)

/-- `P` halts within `T` steps on `input`, for every tape (worst-case running time). -/
def RunsWithin (P : Program) (input : List ℝ) (T : ℕ) : Prop :=
  ∀ ω : Tape, haltTime P input ω ≤ T

/-- A real cell read as a natural number. -/
def decodeNat (r : ℝ) : ℕ := ⌊r⌋₊

/-- A real cell read as a letter in `{0, …, k}`: the nearest integer, clipped to `[0, k]`. -/
def decodeLetter (k : ℕ) (r : ℝ) : Fin (k + 1) :=
  ⟨min ⌊r + 1 / 2⌋₊ k, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The number `M` of chosen measurements. -/
def chosenCount (C : Program) (params : List ℝ) (T : ℕ) (ω : Tape) : ℕ :=
  decodeNat (outCell C params T ω 0)

/-- The `M` chosen Pauli product bases (`0,1,2 = X,Y,Z`). -/
def chosenBases (n : ℕ) (C : Program) (params : List ℝ) (T : ℕ) (ω : Tape) :
    Fin (chosenCount C params T ω) → PBasis n :=
  fun i j => decodeLetter 2 (outCell C params T ω (1 + i.val * n + j.val))

/-- The `M` chosen Pauli observables (`0,1,2,3 = I,X,Y,Z`). -/
def chosenPaulis (n : ℕ) (C : Program) (params : List ℝ) (T : ℕ) (ω : Tape) :
    Fin (chosenCount C params T ω) → Pauli n :=
  fun i j => decodeLetter 3 (outCell C params T ω (1 + i.val * n + j.val))

/-- The basis string with index `i` (first qubit most significant). -/
def ofIndex (n i : ℕ) : Qubits n := fun j => Nat.testBit i (n - 1 - j.val)

/-- The index of a basis string (first qubit most significant). -/
def toIndex {n : ℕ} (z : Qubits n) : ℕ := ∑ j : Fin n, if z j then 2 ^ (n - 1 - j.val) else 0

/-- The amplitude list of `ψ`: `Re ψ_i, Im ψ_i` for `i = 0, …, 2^n − 1`. -/
def ampList {n : ℕ} (ψ : Vec n) : List ℝ :=
  (List.range (2 ^ n)).flatMap fun i => [(ψ (ofIndex n i)).re, (ψ (ofIndex n i)).im]

/-- The vector read from output cells: amplitude of `z` = `out(2·idx z) + i·out(2·idx z + 1)`. -/
def readVec (n : ℕ) (out : ℕ → ℝ) : Vec n :=
  fun z => ⟨out (2 * toIndex z), out (2 * toIndex z + 1)⟩

/-- A list of `M` letter strings of length `n`, as reals. -/
def letterCodes {n M k : ℕ} (L : Fin M → Fin n → Fin k) : List ℝ :=
  (List.finRange M).flatMap fun i => (List.finRange n).map fun j => ((L i j : ℕ) : ℝ)

/-- Basis outcomes `s_i ∈ {±1}^n`, as reals `±1`. -/
def basisOutcomeCodes {n M : ℕ} (o : Fin M → Qubits n) : List ℝ :=
  (List.finRange M).flatMap fun i => (List.finRange n).map fun j => sgn (o i j)

/-- Observable outcomes `X_i ∈ {±1}`, as reals. -/
def obsOutcomeCodes {M : ℕ} (o : Fin M → Bool) : List ℝ :=
  (List.finRange M).map fun i => sgn (o i)

/-- Input of the post-processor after product-basis measurements. -/
def basisPostInput (n : ℕ) (C : Program) (params aux : List ℝ) (T : ℕ) (ω : Tape)
    (o : Fin (chosenCount C params T ω) → Qubits n) : List ℝ :=
  params ++ aux ++ [(chosenCount C params T ω : ℝ)] ++
    letterCodes (chosenBases n C params T ω) ++ basisOutcomeCodes o

/-- Input of the post-processor after Pauli-observable measurements. -/
def obsPostInput (n : ℕ) (C : Program) (params aux : List ℝ) (T : ℕ) (ω : Tape)
    (o : Fin (chosenCount C params T ω) → Bool) : List ℝ :=
  params ++ aux ++ [(chosenCount C params T ω : ℝ)] ++
    letterCodes (chosenPaulis n C params T ω) ++ obsOutcomeCodes o

/-- The post-processor halts within `T₂` steps on every chooser tape, every outcome record and
every tape of its own (product-basis measurements). -/
def BasisPostRunsWithin (n : ℕ) (C Q : Program) (params aux : List ℝ) (T₁ T₂ : ℕ) : Prop :=
  ∀ ω o, RunsWithin Q (basisPostInput n C params aux T₁ ω o) T₂

/-- Same, after Pauli-observable measurements. -/
def ObsPostRunsWithin (n : ℕ) (C Q : Program) (params aux : List ℝ) (T₁ T₂ : ℕ) : Prop :=
  ∀ ω o, RunsWithin Q (obsPostInput n C params aux T₁ ω o) T₂

/-- Probability (lower integral) that the output cells of the post-processor satisfy `Good`,
when each chosen product basis is measured on a fresh copy of the pure state `ψ`. -/
def basisSchemeSuccess (n : ℕ) (C Q : Program) (params aux : List ℝ) (T₁ T₂ : ℕ)
    (ψ : Vec n) (Good : (ℕ → ℝ) → Prop) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, ∑ o : Fin (chosenCount C params T₁ ω) → Qubits n,
    ENNReal.ofReal (∏ i, basisWeight ψ (chosenBases n C params T₁ ω i) (o i)) *
      ∫⁻ ω', (if Good (outCell Q (basisPostInput n C params aux T₁ ω o) T₂ ω') then 1 else 0)
        ∂tapeLaw ∂tapeLaw

/-- Probability (lower integral) that the output cells of the post-processor satisfy `Good`,
when each chosen Pauli observable is measured on a fresh copy of the state `ρ`. -/
def obsSchemeSuccess (n : ℕ) (C Q : Program) (params aux : List ℝ) (T₁ T₂ : ℕ)
    (ρ : Op (Qubits n)) (Good : (ℕ → ℝ) → Prop) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω, ∑ o : Fin (chosenCount C params T₁ ω) → Bool,
    ENNReal.ofReal (∏ i, obsWeight ρ (chosenPaulis n C params T₁ ω i) (o i)) *
      ∫⁻ ω', (if Good (outCell Q (obsPostInput n C params aux T₁ ω o) T₂ ω') then 1 else 0)
        ∂tapeLaw ∂tapeLaw

end PauliPureTomo


