-- Prove2me | Definitions.hex_b9.hex_37.Def_GL2QFT_Circuits_CyclicPhase
-- name    : GL2QFT_Circuits_CyclicPhase
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T05:49:49.277694+00:00
-- url     : https://prove2.me/theorems/b93776e6-cb9a-5b75-b7be-1064efcb5ac0
-- title:
--   Fixed-point quotient register for modular Fourier phases
-- statement:
--   The two low words contain the input integers. An unsigned work word holds the full quotient $\lfloor 2^bxy/N\rfloor$, including its integer part. The wires between the input and quotient are reserved for reversible arithmetic. The last wire can compensate the global phase of determinant-one rotations. A polynomial-time layer printer supplies its unary gate count and instruction stream.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C. Fixed-point phase arithmetic and phase-gradient application for the arbitrary-modulus Fourier circuit.

import Definitions.hex_cd.hex_b5.Def_GL2QFT_Circuits_CyclicInterval

noncomputable section
open Classical QAlgorithms QAlgorithms.Complexity
namespace GL2QFT.Circuits.CyclicPhase

/-- Binary precision used for a modulus fitting in w bits. -/
def precision (w k : ℕ) := 2*w+k+6
/-- Width of the full fixed-point quotient, including its integer part. -/
def span (w b : ℕ) := 2*w+b+1
/-- The two input words are low, followed by arithmetic scratch and the quotient word. -/
def offset (w b : ℕ) := 2*w+10+192*(span w b+1)^2
def wires (w b : ℕ) := offset w b+span w b+1
def basis (w b x y u : ℕ) : Qubits (wires w b) := fun i =>
  if i.val< w then x.testBit i.val else if i.val<2*w then y.testBit (i.val-w)
  else if offset w b≤ i.val ∧ i.val< offset w b+span w b then u.testBit (i.val-offset w b) else false
def quotient (b N x y : ℕ) := 2^b*x*y/N
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*t : ℝ))
/-- Unary word lengths and a self-delimiting binary modulus. -/
def input (w b N : ℕ) : Str := encNat w++encNat b++LocalHamiltonian.encBin N
abbrev Layers := ∀ w b N : ℕ, List (Instr (wires w b))
/-- Separate size and instruction streams make concatenation of layers literal. -/
def printed (c : Layers) := ∃ (size body : Str → Str) (K : ℕ),
  PolyTimeComputable size ∧ PolyTimeComputable body ∧ ∀ w b N, 1≤ N → N≤2^w →
    size (input w b N)=List.replicate (c w b N).length true ∧
    body (input w b N)=((c w b N).map encInstr).flatten ∧
    (c w b N).length≤ K*(w+b+K+1)^K

end GL2QFT.Circuits.CyclicPhase


