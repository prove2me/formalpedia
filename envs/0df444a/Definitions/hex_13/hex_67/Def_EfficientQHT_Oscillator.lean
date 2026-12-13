-- Prove2me | Definitions.hex_13.hex_67.Def_EfficientQHT_Oscillator
-- name    : EfficientQHT_Oscillator
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-12T23:25:01.8505+00:00
-- url     : https://prove2.me/theorems/13673622-1e8d-5a24-8499-684bf72916ac
-- title:
--   Position, momentum and the low-energy subspace
-- statement:
--   Use the centered Fourier transform on $M=2^q$ basis states and position spacing $\sqrt{2\pi/M}$. The standard Gaussian grid from the LTF mission is divided by $\sqrt{2}$. Momentum is Fourier conjugate to position, and $H=(X^2+P^2)/2$. The evolution is the matrix exponential. An ordered basis has orthonormal columns diagonalizing $H$ with nondecreasing eigenvalues. The low-energy state uses its first $N$ columns.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §3, Theorem 1

import Mathlib
import Definitions.hex_45.hex_dc.Def_Section5Verified_Section5FourierCircuit

namespace EfficientQHT
open QAlgorithms QuantumLTF.Example
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
noncomputable section

def position (q : ℕ) : Matrix (Qubits q) (Qubits q) ℂ :=
  Matrix.diagonal fun z => ((scalarGrid z / Real.sqrt 2 : ℝ) : ℂ)

def momentum (q : ℕ) : Matrix (Qubits q) (Qubits q) ℂ :=
  (section5_centered_fourier q)ᴴ * position q * section5_centered_fourier q

def hamiltonian (q : ℕ) : Matrix (Qubits q) (Qubits q) ℂ :=
  (2:ℂ)⁻¹ • (position q ^ 2 + momentum q ^ 2)

def evolve (q : ℕ) (t : ℝ) : Matrix (Qubits q) (Qubits q) ℂ :=
  NormedSpace.exp ((-Complex.I * (t:ℂ)) • hamiltonian q)

def orderedBasis {q : ℕ} (B : Matrix (Qubits q) (Fin (2^q)) ℂ) : Prop :=
  Bᴴ * B = 1 ∧ ∃ e : Fin (2^q) → ℝ, Monotone e ∧
    hamiltonian q * B = B * Matrix.diagonal (fun j => (e j : ℂ))

def lowState {q N : ℕ} (B : Matrix (Qubits q) (Fin (2^q)) ℂ)
    (h : N ≤ 2^q) (c : Fin N → ℂ) : EuclideanSpace ℂ (Qubits q) :=
  ∑ i, c i • WithLp.toLp 2 (fun z => B z (Fin.castLE h i))
end
end EfficientQHT


