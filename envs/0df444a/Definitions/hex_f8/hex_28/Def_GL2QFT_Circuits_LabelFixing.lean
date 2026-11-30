-- Prove2me | Definitions.hex_f8.hex_28.Def_GL2QFT_Circuits_LabelFixing
-- name    : GL2QFT_Circuits_LabelFixing
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T01:57:34.416459+00:00
-- url     : https://prove2.me/theorems/f828cf21-38ff-4d05-8d30-5e50b57b9bf8
-- title:
--   Orbit labels and two-dimensional blocks for the QFT label-fixing gate
-- statement:
--   The intermediate register retains the central character, a canonical orbit label, and one bit. A split fixed label and its nonsplit norm lift share the same block. A nonfixed orbit is stored by its ordered principal-series label or its canonical cuspidal label. The extra bit records the input order and subsequently selects one of the two output rows. A separate flag records whether the block is fixed.
--
--   The local gate is Hadamard on a regular orbit. On a fixed block it is the real orthogonal matrix
--   $$
--   \begin{pmatrix} c&s\\s&-c\end{pmatrix},\qquad
--   c=\sqrt{(q+1)/(2q)},\quad s=\sqrt{(q-1)/(2q)}.
--   $$
--   The physical output map sends the two fixed rows to Steinberg and determinant labels, and the two regular rows to physical and unused copies of the same irreducible label.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573, §6.5, definition and implementation of the label-fixing gate (arXiv v1, Lemma 6.30 and Figure 9). The orbit-tag description adapts the verified Prove2Me formalization GL2QFT.Circuits.canonMbr_Rfix_valid.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

/-! Registers for the label-fixing gate of Bruinsma et al., §6.5.
The orbit labels, order tag and basis maps are adapted from the previously
verified Prove2Me proof of GL2QFT.Circuits.canonMbr_Rfix_valid (Apache-2.0). -/
noncomputable section
open Classical GL2QFT GL2QFT.FieldData GL2QFT.Circuits
  GL2QFT.Supplement.AGammaGates QAlgorithms
namespace GL2QFT.Circuits.LabelFixing

abbrev RFixBlock (D : FieldData) :=
  D.Lab ⊕ {ab : D.Lab × D.Lab // ab.1.val < ab.2.val} ⊕ {k : D.Lab2 // D.IsCuspLabel k}

def blockLeft {D : FieldData} : RFixBlock D → D.Irr ⊕ D.Irr
  | .inl δ => .inl (.inr (.inl δ))
  | .inr (.inl ab) => .inl (.inr (.inr (.inl ab)))
  | .inr (.inr k) => .inl (.inr (.inr (.inr k)))

def blockRight {D : FieldData} : RFixBlock D → D.Irr ⊕ D.Irr
  | .inl δ => .inl (.inl δ)
  | .inr (.inl ab) => .inr (.inr (.inr (.inl ab)))
  | .inr (.inr k) => .inr (.inr (.inr (.inr k)))

def rfixTag (D : FieldData) (γ : D.Lab) (i : BranchOut D γ) : RFixBlock D × Bool :=
  match i with
  | .inl δ =>
      if δ = γ - δ then (.inl δ, false)
      else if hlt : δ.val < (γ - δ).val then (.inr (.inl ⟨(δ, γ - δ), hlt⟩), false)
      else if hgt : (γ - δ).val < δ.val then (.inr (.inl ⟨(γ - δ, δ), hgt⟩), true)
      else (.inl δ, false)
  | .inr θ =>
      if D.q + 1 ∣ θ.1.val then (.inl ((θ.1.val / (D.q + 1) : ℕ) : D.Lab), true)
      else if hcusp1 : D.IsCuspLabel θ.1 then (.inr (.inr ⟨θ.1, hcusp1⟩), false)
      else if hcusp2 : D.IsCuspLabel ((D.q : D.Lab2) * θ.1) then (.inr (.inr ⟨_, hcusp2⟩), true)
      else (.inl 0, true)

abbrev Label (D : FieldData) := D.Lab × RFixBlock D
abbrev Mid (D : FieldData) := Label D × Bool

/-- Retain the central character, the canonical block, and the input's order bit. -/
def sortInput (D : FieldData) (x : BranchPair D) : Mid D :=
  let t := rfixTag D x.1 x.2
  ((x.1, t.1), t.2)

/-- Route the two output rows of a block to their physical or unused labels. -/
def readOutput (D : FieldData) (m : Mid D) : D.Lab × (D.Irr ⊕ D.Irr) :=
  (m.1.1, if m.2 then blockRight m.1.2 else blockLeft m.1.2)

def isFixed {D : FieldData} : RFixBlock D → Bool
  | .inl _ => true
  | .inr _ => false

def spectator (D : FieldData) (k : Label D) : Qubits (5 * D.labW) :=
  padTo (5 * D.labW) (D.gammaIrrCode (k.1, .inr k.2))

def record (D : FieldData) (m : Mid D) : Label D × (Bool × Qubits 1) :=
  (m.1, isFixed m.1.2, fun _ => m.2)

def midCode (D : FieldData) (m : Mid D) : Qubits (5 * D.labW + (1 + 1)) :=
  appendCode (spectator D) (boolAppCode (fun z : Qubits 1 => z)) (record D m)

/-- Hadamard on a regular orbit; the determinant–Steinberg reflection on a fixed orbit. -/
def oneBit (D : FieldData) (fixed : Bool) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun o i =>
    let c : ℂ := if fixed then (Real.sqrt (((D.q : ℝ) + 1) / (2 * D.q)) : ℂ) else isqrt 2
    let s : ℂ := if fixed then (Real.sqrt (((D.q : ℝ) - 1) / (2 * D.q)) : ℂ) else isqrt 2
    match o 0, i 0 with
    | false, false => c
    | true, true => -c
    | _, _ => s

def localGate (D : FieldData) : Matrix (Bool × Qubits 1) (Bool × Qubits 1) ℂ :=
  ctrlMat (oneBit D false) (oneBit D true)

def mix (D : FieldData) : Matrix (Mid D) (Mid D) ℂ :=
  (frameMat (A := Label D) (localGate D)).submatrix (record D) (record D)

end GL2QFT.Circuits.LabelFixing


