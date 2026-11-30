-- Prove2me | Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
-- name    : GL2QFT_Circuits_CyclicClock
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T06:21:09.870066+00:00
-- url     : https://prove2.me/theorems/263cec35-5dc7-5a9f-aa40-7583bef02de4
-- title:
--   Physical clock register for coherent cyclic frequency estimation
-- statement:
--   Store two $w$-bit residues, a $t$-bit dyadic clock and clean workspace. The clock-readout state is the coherent sum of modular phase-estimation amplitudes tensored with the original Fourier eigenstate. The circuit printer returns a gate count and a stream of Clifford+$T$ instructions.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026, phase estimation; R. Cleve and J. Watrous, Fast parallel circuits for the quantum Fourier transform, arXiv:quant-ph/0006004, Section 7.1.

import Definitions.hex_6f.hex_27.Def_GL2QFT_Circuits_CyclicFrequency

noncomputable section
open Classical QAlgorithms QAlgorithms.Complexity
namespace GL2QFT.Circuits.CyclicClock

/-- Physical layout: two residue words, a contiguous dyadic clock, a clean workspace. -/
def host (w t : ℕ) := 2*w+t+16+4096*(2*w+t+16)^2
def order (t : ℕ) := 2^t
instance (t : ℕ) : NeZero (order t) := ⟨(Nat.two_pow_pos t).ne'⟩
def word (w t N : ℕ) (a z : ZMod N) (j : ZMod (order t)) : Qubits (host w t) :=
  padTo (host w t) (appendCode (appendCode (zmodCode w N) (zmodCode w N)) (zmodCode t (order t)) ((a,z),j))
def eigen (w t N : ℕ) [NeZero N] (a x : ZMod N) (j : ZMod (order t)) : EuclideanSpace ℂ (Qubits (host w t)) :=
  ∑ z : ZMod N,qftModMat N z x • ket (word w t N a z j)
def measured (w t N : ℕ) [NeZero N] (a x : ZMod N) : EuclideanSpace ℂ (Qubits (host w t)) :=
  ∑ j : ZMod (order t),CyclicFrequency.amplitude N (order t) x j • eigen w t N a x j
abbrev Layers := ∀ w t N : ℕ,List (Instr (host w t))
def printed (c : Layers) := ∃ (size body : Str → Str) (K : ℕ),
  PolyTimeComputable size ∧ PolyTimeComputable body ∧ ∀ w t N,1≤ N → N≤2^w →
    size (CyclicPhase.input w t N)=List.replicate (c w t N).length true ∧
    body (CyclicPhase.input w t N)=((c w t N).map encInstr).flatten ∧
    (c w t N).length≤ K*(w+t+K+1)^K

end GL2QFT.Circuits.CyclicClock


