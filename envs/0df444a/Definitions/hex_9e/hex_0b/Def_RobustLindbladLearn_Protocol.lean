-- Prove2me | Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol
-- name    : RobustLindbladLearn_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:02.424561+00:00
-- url     : https://prove2.me/theorems/9e0b736e-23ee-5844-9234-33dbdd82a7c5
-- title:
--   Product-Pauli shots, nonadaptive protocols with Born-rule law (Assumption 4.4) and adaptive protocols of Section 7
-- statement:
--   Upper-bound access model: a shot (time, prepared product Pauli eigenstate, measured product Pauli basis), its Born probability under e^{tL} (Assumption 4.4), nonadaptive protocols with uniformly seeded shots and a classical output map, success probability, time window, total evolution time, number of distinct times. Lower-bound access model (Section 7): adaptive protocols with an initial random seed, per-shot arbitrary product single-qubit input states, times and Pauli bases depending on the past transcript, admissibility (t ≤ t_max), and the transcript law.
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, p. 3; Section 4.2, p. 29; Section 7, p. 40

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Product-Pauli access models and learning protocols

Möbus, Bergamaschi, Stilck França, Rouzé, arXiv:2606.23652v2: the access model of the upper
bounds (p. 3; Section 4.2, p. 29; Assumption 4.4) and of the lower bounds (Section 7, p. 40).

**Upper bounds (nonadaptive).** One sample (shot, channel use) prepares a product of single-qubit
Pauli eigenstates, evolves under `e^{tL}` for one preassigned time `t`, and measures every qubit
in a single-qubit Pauli basis; the outcome follows the Born rule (Assumption 4.4). A protocol is a
fixed finite list of shots whose settings are drawn independently and uniformly from finite seed
sets (this covers the random product-Pauli ensembles of the process-shadow routine), followed by a
classical output map of all records. The protocol is chosen before the unknown generator and may
depend only on the supplied inputs; its sample count `N` is deterministic.

**Lower bounds (adaptive).** Each shot prepares an arbitrary tensor product of single-qubit
states, evolves for some `0 ≤ t ≤ t_max`, measures every qubit in a single-qubit Pauli basis and
records the product outcome; every choice (and the final estimate) may depend on the past
transcript and on an initial random seed with an arbitrary finite law.
-/

noncomputable section

namespace RobustLindbladLearn

open LindbladTolerant.Testing

variable {n : ℕ}

/-- Product outcomes: one bit per qubit (`false = +1`, `true = −1`). -/
abbrev Outcome (n : ℕ) : Type := Fin n → Bool

/-- One shot of the upper-bound access model: the evolution time, the prepared product Pauli
eigenstate (basis `X, Y, Z` = `0, 1, 2` and sign of every qubit) and the measured single-qubit
Pauli basis of every qubit. -/
structure Setting (n : ℕ) where
  /-- the preassigned evolution time -/
  time : ℝ
  /-- the prepared eigenbasis of each qubit -/
  inBasis : Fin n → Fin 3
  /-- the prepared eigenvalue sign of each qubit -/
  inSign : Fin n → Bool
  /-- the measured Pauli basis of each qubit -/
  measBasis : Fin n → Fin 3

/-- The Born probability `Tr[Π_y e^{tL}(ρ_in)]` of the product outcome `y` (Assumption 4.4), with
`Π_y = ⊗_j (I + (−1)^{y_j} σ_{b_j})/2`. -/
def bornProb (L : SOp n) (s : Setting n) (y : Outcome n) : ℝ :=
  (prodEig s.measBasis y * app (evolution L s.time) (prodEig s.inBasis s.inSign)).trace.re

/-- A nonadaptive protocol with outputs in `Out`: `N` shots; shot `i` draws its seed uniformly
from `Fin (nSeed i)` (independently of all other shots) and runs the setting `setting i seed`;
`output` maps the records (seed and outcome of every shot) to the estimate. -/
structure Protocol (n : ℕ) (Out : Type) where
  /-- number of samples (shots) -/
  N : ℕ
  /-- size of the uniform seed set of each shot -/
  nSeed : Fin N → ℕ
  /-- the setting of shot `i` with seed `ω` -/
  setting : (i : Fin N) → Fin (nSeed i) → Setting n
  /-- the classical output map -/
  output : ((i : Fin N) → Fin (nSeed i) × Outcome n) → Out

/-- The records of a protocol: seed and outcome of each shot. -/
abbrev Protocol.Record {Out : Type} (P : Protocol n Out) : Type :=
  (i : Fin P.N) → Fin (P.nSeed i) × Outcome n

/-- The probability that the output of `P` satisfies `E` when every shot evolves under the
generator `L` for its preassigned time: independent uniform seeds and Born-rule outcomes of
`e^{tL}` (Assumption 4.4). -/
def succProb {Out : Type} (P : Protocol n Out) (L : SOp n) (E : Out → Prop) : ℝ :=
  ∑ ρ : P.Record,
    (∏ i : Fin P.N, ((P.nSeed i : ℝ)⁻¹ * bornProb L (P.setting i (ρ i).1) (ρ i).2)) *
      (if E (P.output ρ) then 1 else 0)

/-- Every evolution time lies in `[0, T]`. -/
def Protocol.TimesIn {Out : Type} (P : Protocol n Out) (T : ℝ) : Prop :=
  ∀ i ω, 0 ≤ (P.setting i ω).time ∧ (P.setting i ω).time ≤ T

/-- The total evolution time `Σ_i t_i` of every realization of the seeds is at most `τ`. -/
def Protocol.TotalTimeLE {Out : Type} (P : Protocol n Out) (τ : ℝ) : Prop :=
  ∀ ω : (i : Fin P.N) → Fin (P.nSeed i), ∑ i, (P.setting i (ω i)).time ≤ τ

/-- The number of distinct evolution times used by `P`. -/
def Protocol.numTimes {Out : Type} (P : Protocol n Out) : ℕ :=
  ((Finset.univ : Finset (Σ i : Fin P.N, Fin (P.nSeed i))).image
    (fun x => (P.setting x.1 x.2).time)).card

/-! ## Adaptive protocols of the lower bounds (Section 7) -/

/-- An adaptive product-Pauli protocol with `N` shots and outputs in `Out` (Section 7, p. 40): an
initial seed `ω ∈ Fin nSeed` with law `w`; given the seed and the past transcript `h`, the next shot
prepares the tensor-product state `⊗_j input ω h j`, evolves for `time ω h` and measures qubit `j`
in the Pauli basis `basis ω h j`; the estimate is `output ω` of the full transcript. -/
structure AdProtocol (n : ℕ) (Out : Type) where
  /-- number of shots -/
  N : ℕ
  /-- size of the seed set -/
  nSeed : ℕ
  /-- the seed law -/
  w : Fin nSeed → ℝ
  /-- the single-qubit input states of the next shot -/
  input : Fin nSeed → List (Outcome n) → Fin n → Op Bool
  /-- the evolution time of the next shot -/
  time : Fin nSeed → List (Outcome n) → ℝ
  /-- the measured Pauli bases of the next shot -/
  basis : Fin nSeed → List (Outcome n) → Fin n → Fin 3
  /-- the estimator -/
  output : Fin nSeed → (Fin N → Outcome n) → Out

/-- Admissibility with maximal evolution time `t_max`: a probability law on seeds, single-qubit
density matrices as inputs, and every time in `[0, t_max]`. -/
def AdProtocol.Admissible {Out : Type} (P : AdProtocol n Out) (tmax : ℝ) : Prop :=
  (∀ ω, 0 ≤ P.w ω) ∧ ∑ ω, P.w ω = 1 ∧
  (∀ ω h j, IsDensity (P.input ω h j)) ∧ ∀ ω h, 0 ≤ P.time ω h ∧ P.time ω h ≤ tmax

/-- The Born probability of the product outcome `y` of one adaptive shot under `L`. -/
def adBorn (L : SOp n) (ρ : Fin n → Op Bool) (t : ℝ) (b : Fin n → Fin 3) (y : Outcome n) : ℝ :=
  (prodEig b y * app (evolution L t) (tensorQ ρ)).trace.re

/-- The probability that the estimate of `P` satisfies `E` under the generator `L`: seed law
times the product of the conditional Born probabilities along the adaptive transcript. -/
def adProb {Out : Type} (P : AdProtocol n Out) (L : SOp n) (E : Out → Prop) : ℝ :=
  ∑ ω : Fin P.nSeed, P.w ω * ∑ y : Fin P.N → Outcome n,
    (∏ j : Fin P.N, adBorn L (P.input ω ((List.ofFn y).take j))
      (P.time ω ((List.ofFn y).take j)) (P.basis ω ((List.ofFn y).take j)) (y j)) *
      (if E (P.output ω y) then 1 else 0)

end RobustLindbladLearn


