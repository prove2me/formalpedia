-- Prove2me | Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency
-- name    : GL2QFT_Circuits_CyclicFrequency
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T06:12:08.104625+00:00
-- url     : https://prove2.me/theorems/6f27fa80-0937-5728-850b-76158a21dc50
-- title:
--   Finite-clock Fourier estimator and its clean return amplitude
-- statement:
--   For the eigenphase $x/N$, an $M$-point clock has amplitudes given by the finite geometric sum with phase difference $x/N-y/M$. Round $Ny/M$ to the nearest integer and reduce modulo $N$. The success probability includes the wrap at the edge of the clock. The physical input is $|a,F_x\rangle$ and the ideal output is $|F_x,a-x\rangle$ with all other wires zero.
-- source:
--   R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1; A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Positive Fourier convention as in Quantum Fourier transform toolbox, arXiv:2608.28573.

import Definitions.hex_b9.hex_37.Def_GL2QFT_Circuits_CyclicPhase
import Mathlib.Algebra.Order.Round

noncomputable section
open Classical QAlgorithms QAlgorithms.Complexity
namespace GL2QFT.Circuits.CyclicFrequency

/-- Number of work bits in the dyadic phase-estimation register. -/
def depth (w k : ℕ) := 8*w+2*k+12
def clock (w k : ℕ) := 2^(depth w k)
instance (w k : ℕ) : NeZero (clock w k) := ⟨(Nat.two_pow_pos _).ne'⟩
/-- Round the estimated phase to the nearest residue, with wraparound. -/
def readout (N M : ℕ) (y : ZMod M) : ZMod N := (round ((N:ℝ)*y.val/M) : ℤ)
/-- Finite Fourier amplitude of a freshly initialized phase-estimation clock. -/
def amplitude (N M : ℕ) [NeZero M] (x : ZMod N) (y : ZMod M) : ℂ :=
  (M:ℂ)⁻¹ * ∑ j ∈ Finset.range M, (CyclicPhase.phase ((x.val:ℝ)/N-(y.val:ℝ)/M))^j
def success (N M : ℕ) [NeZero M] (x : ZMod N) : ℝ :=
  ∑ y : ZMod M, if readout N M y=x then ‖amplitude N M x y‖^2 else 0
/-- Encoded two-register eigenstates before and after frequency subtraction and interchange. -/
def state (swap : Bool) (w m N : ℕ) [NeZero N] (a x : ZMod N) : EuclideanSpace ℂ (Qubits m) :=
  ∑ z : ZMod N, qftModMat N z x • ket (padTo m (appendCode (zmodCode w N) (zmodCode w N)
    (if swap then (z,a-x) else (a,z))))
/-- A phase-sensitive real overlap. Uncomputation turns the probability of a correct
clock readout into the overlap with the clean ideal output. -/
def overlap (w m N : ℕ) [NeZero N] (c : List (Instr m)) (a x : ZMod N) : ℝ :=
  (inner ℂ (state true w m N a x) (act (circUnitary c) (state false w m N a x))).re

end GL2QFT.Circuits.CyclicFrequency


