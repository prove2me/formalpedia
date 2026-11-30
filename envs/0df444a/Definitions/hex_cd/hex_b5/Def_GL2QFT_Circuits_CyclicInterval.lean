-- Prove2me | Definitions.hex_cd.hex_b5.Def_GL2QFT_Circuits_CyclicInterval
-- name    : GL2QFT_Circuits_CyclicInterval
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T05:19:29.075031+00:00
-- url     : https://prove2.me/theorems/cdb54cfb-9acb-5438-9766-184fe92d9cc2
-- title:
--   Dyadic proposal space and phase reflections for cyclic interval states
-- statement:
--   A positive modulus and a sufficiently wide output register are given by polynomial-time classical printers. The proposal space appends one high coin bit to the ordinary little-endian residue code. Its accepted subspace is spanned by the first $N$ residue words with coin zero. Two diagonal reflections mark the all-zero word and the complement of the accepted subspace.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, Appendix C, arbitrary-modulus Fourier transform. The exact amplification construction uses the reflection identity of Brassard, Høyer, Mosca and Tapp, Quantum Amplitude Amplification and Estimation, arXiv:quant-ph/0005055, §2.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

/-! Interval-state preparation for the arbitrary-modulus Fourier transform.
The low word stores an element of Z/NZ. One high coin wire distinguishes the
accepted component in a dyadic proposal. -/
noncomputable section
open scoped Matrix
open Classical QAlgorithms QAlgorithms.Complexity
namespace GL2QFT.Circuits.CyclicInterval

/-- Classically printed modulus and register width with the bounds of the cyclic QFT. -/
structure Data where
  P : FieldData → Prop
  N : FieldData → ℕ
  W : FieldData → ℕ
  nz : ∀ D, NeZero (N D)
  fits : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2^(W D)
  modulusPrinter : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D)
  widthPrinter : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D)
  widthBound : ∃ c : ℕ, ∀ D, P D → W D ≤ c*(Nat.log 2 D.q+2)^c

instance (A : Data) (D : FieldData) : NeZero (A.N D) := A.nz D
abbrev Word (A : Data) (D : FieldData) := Qubits (A.W D+1)
abbrev Family (A : Data) := ∀ D, Matrix (Word A D) (Word A D) ℂ
def encoded (A : Data) (D : FieldData) (j : ZMod (A.N D)) : Word A D :=
  padTo (A.W D+1) (zmodCode (A.W D) (A.N D) j)
def good (A : Data) (D : FieldData) (x : Word A D) : Prop := ∃ j,encoded A D j=x
def implements (A : Data) (F : Family A) := UniformlyImplementsOn A.P (fun D => (id : Word A D → _)) (fun D => (id : Word A D → _)) F
def unitary (A : Data) (F : Family A) := ∀ D,A.P D → (F D)ᴴ*F D=1 ∧ F D*(F D)ᴴ=1
def zeroReflection (A : Data) : Family A := fun _ => Matrix.diagonal fun x => if x=(fun _ => false) then (-1:ℂ) else 1
def rejectReflection (A : Data) : Family A := fun D => Matrix.diagonal fun x => if good A D x then (1:ℂ) else -1

end GL2QFT.Circuits.CyclicInterval


