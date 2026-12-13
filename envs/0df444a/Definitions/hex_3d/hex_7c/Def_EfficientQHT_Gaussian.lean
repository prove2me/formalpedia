-- Prove2me | Definitions.hex_3d.hex_7c.Def_EfficientQHT_Gaussian
-- name    : EfficientQHT_Gaussian
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-12T23:25:12.952429+00:00
-- url     : https://prove2.me/theorems/3d7c0219-534b-50d6-a8c6-db652c1b4141
-- title:
--   Gaussian Hermite coefficients, query circuits and output laws
-- statement:
--   Take independent standard normal coordinates and products of normalized probabilists’ Hermite polynomials. A Boolean true value encodes $-1$. Inputs are constant on half-open dyadic cells of side $2^{-P}$. The phase oracle is diagonal on the LTF grid. The value oracle XORs the unsigned offset code for $(1+f)2^R$ into a separate register. Born probabilities start with every wire zero. Readout uses disjoint bit blocks and trials use independent copies. Low mass sums squared coefficients through total degree $d$. A valid list includes all magnitudes at least $\tau$ and excludes those below $\tau/2$.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §5, Algorithms 3–5, Definitions 55 and 59

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

namespace EfficientQHT
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership MeasureTheory
noncomputable section
open scoped Classical
variable {n q m r : ℕ}

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Index (n : ℕ) := Fin n → ℕ

def normalLaw (n : ℕ) : Measure (Point n) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

def cells {α : Type} (P : ℕ) (f : Point n → α) : Prop :=
  ∀ x y, (∀ i, ⌊x i * (2:ℝ)^P⌋ = ⌊y i * (2:ℝ)^P⌋) → f x = f y

def signed (f : Point n → Bool) (x : Point n) : ℝ := if f x then -1 else 1

def coeff (f : Point n → ℝ) (v : Index n) : ℝ :=
  ∫ x, f x * ∏ i, hermiteFn (v i) (x i) ∂normalLaw n

def energy (f : Point n → ℝ) : ℝ := ∫ x, (f x)^2 ∂normalLaw n

def lowMass (d : ℕ) (f : Point n → Bool) : ℝ :=
  ∑ v : Fin n → Fin (d+1), if (∑ i, (v i).val) ≤ d then
    (coeff (signed f) (fun i => (v i).val))^2 else 0

def phaseQuery (q : ℕ) (f : Point n → Bool) : Matrix (Qubits (n*q)) (Qubits (n*q)) ℂ :=
  Matrix.diagonal fun z => (signed f (fun i => gridPoint (n:=n) (q:=q) z i) : ℂ)

def valueQuery (q P : ℕ) (f : Point n → ℝ) :
    Matrix (Qubits (n*q+(P+2))) (Qubits (n*q+(P+2))) ℂ :=
  Matrix.of fun y z =>
    let x := z ∘ Fin.castAddEmb (P+2)
    let w := natToBits (P+2) ⌊(1 + f (fun i => gridPoint (n:=n) (q:=q) x i)) * (2:ℝ)^P⌋₊
    if y = Fin.append x (fun j => xor (z (Fin.natAdd (n*q) j)) (w j)) then 1 else 0

abbrev Experiment (a m : ℕ) := OracleCircuit gates12 (fun _ : Fin 1 => a) m

def born {a : ℕ} (U : Experiment a m) (F : Matrix (Qubits a) (Qubits a) ℂ)
    (y : Qubits m) : ℝ :=
  ‖U.unitary (fun _ => F) y (fun _ => false)‖^2

def readIndex (n q : ℕ) (out : Fin (n*q) ↪ Fin m) (y : Qubits m) : Index n :=
  fun i => bitsToNat (fun j => y (out (finProdFinEquiv (i,j))))

def eventProb {α : Type} [Fintype α] (p : α → ℝ) (A : α → Prop) : ℝ :=
  ∑ y, if A y then p y else 0

def trials (p : Qubits m → ℝ) (ys : Fin r → Qubits m) : ℝ := ∏ j, p (ys j)

def acceptsLow (d : ℕ) (a b : ℝ) (read : Qubits m → Index n)
    (ys : Fin r → Qubits m) : Prop :=
  (r:ℝ) * (1-(a+b)/2) <
    ∑ j, if (∑ i, read (ys j) i) ≤ d then (1:ℝ) else 0

def validList (τ : ℝ) (f : Point n → ℝ) (L : Finset (Index n)) : Prop :=
  ∀ v, (τ ≤ |coeff f v| → v ∈ L) ∧ (v ∈ L → τ/2 ≤ |coeff f v|)
end
end EfficientQHT


