-- Prove2me | Definitions.hex_38.hex_55.Def_GL2QFT_Circuits_ExceptionalPreparation
-- name    : GL2QFT_Circuits_ExceptionalPreparation
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T02:55:57.467556+00:00
-- url     : https://prove2.me/theorems/3855b3d9-ae73-575d-b7fe-4d3b2defe05a
-- title:
--   Clean workspace and preparation columns for exceptional reflections
-- statement:
--   The circuit register contains the central character, the extended representation label, and clean work. The suffix has $(w+2)^{c+2}$ wires for $w=\lceil\log_2(q^2)\rceil$ and a fixed family constant $c$. The all-zero suffix is marked by a phase of minus one. A preparer sends that suffix to the normalized exceptional vector on the physical rows in every occupied slot. In an empty slot its column must be orthogonal to every physical row. An extra bit suffices to accommodate this empty-slot flag.
-- source:
--   C. Bruinsma et al., Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B (v1 Lemmas 6.31–6.32 and Figure 10). The Boolean marking circuit uses reversible prefix tests and the standard exact Clifford+T implementation of Toffoli.

import Definitions.hex_69.hex_3a.Def_GL2QFT_Circuits_ExceptionalReflections

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.Exceptional

/-- A polynomial workspace allowance, with a single exponent for the entire family. -/
def suffixWidth (D : FieldData) (c : ℕ) := (D.labW+2)^(c+2)

abbrev Suffix (D : FieldData) (c : ℕ) := Qubits (suffixWidth D c)
abbrev Ambient (D : FieldData) (c : ℕ) := D.Lab × Suffix D c

def gammaWord (D : FieldData) (γ : D.Lab) : Qubits D.labW := fun i => γ.val.testBit i.val

def ambientCode (D : FieldData) (c : ℕ) :
    Ambient D c → Qubits (D.labW+suffixWidth D c) := appendCode (gammaWord D) id

/-- The part of the published extended encoding after the central-character prefix,
with its clean high wires. -/
def physical (D : FieldData) (c : ℕ) (γ : D.Lab) (o : Out D) : Suffix D c :=
  fun i => padTo (D.labW+suffixWidth D c) (gammaExtCode D (γ,o)) (Fin.natAdd D.labW i)

def zeroPhase {n : ℕ} : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.diagonal fun x => if x = (fun _ => false) then -1 else 1

/-- The zero-suffix column for a genuine root is its exceptional normal on the
physical rows. For an empty slot the prepared column may use any workspace state
orthogonal to the physical rows. -/
def PreparesNormal (D : FieldData) (c : ℕ) (b : Bool)
    (F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ) : Prop :=
  (∀ (γ α : D.Lab), 2*α=γ → slot D α=b → ∀ z,
    F γ z (fun _ => false) = ∑ o : Out D,
      if physical D c γ o = z then normal D γ α o else 0) ∧
  (∀ γ : D.Lab, roots D γ b = ∅ → ∀ o : Out D,
    F γ (physical D c γ o) (fun _ => false) = 0)

end GL2QFT.Circuits.Exceptional


