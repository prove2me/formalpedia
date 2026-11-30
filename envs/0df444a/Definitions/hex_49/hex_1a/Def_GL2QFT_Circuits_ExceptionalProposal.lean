-- Prove2me | Definitions.hex_49.hex_1a.Def_GL2QFT_Circuits_ExceptionalProposal
-- name    : GL2QFT_Circuits_ExceptionalProposal
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T03:31:40.795786+00:00
-- url     : https://prove2.me/theorems/491a02d1-7bf6-5d14-baa8-f22a733490ec
-- title:
--   Heralded preparation of exceptional magnitudes
-- statement:
--   In a fixed root slot, mark rejection by the last suffix qubit. In an occupied central-character block, the accepted component of the unitary’s zero-input column must be exactly half the unsigned Householder normal. In an empty block its column must vanish on physical labels. This permits arbitrary amplitudes on rejected workspace states.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional normal. The success-marker construction uses the one-iteration amplitude-amplification identity.

import Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.Exceptional

/-- The last suffix wire is clean on every encoded physical row. A successful
proposal leaves this flag at zero. -/
def rejectionWire (D : FieldData) (c : ℕ) : Fin (suffixWidth D c) :=
  ⟨suffixWidth D c-1,by
    have h : 0 < suffixWidth D c := by unfold suffixWidth; positivity
    omega⟩

def rejectPhase (D : FieldData) (c : ℕ) : Matrix (Suffix D c) (Suffix D c) ℂ :=
  Matrix.diagonal fun z => if z (rejectionWire D c) then -1 else 1

/-- In an occupied slot the accepted component of the first column equals
one half of the desired unsigned state. Its remaining amplitudes may be
arbitrary. Empty-slot columns only need to vanish on physical data rows. -/
def ProposesWeight (D : FieldData) (c : ℕ) (b : Bool)
    (F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ) : Prop :=
  (∀ (γ α : D.Lab), 2*α=γ → slot D α=b → ∀ z,
    (if z (rejectionWire D c) then 0 else F γ z (fun _ => false)) =
      (1/2:ℂ) * ∑ o : Out D, if physical D c γ o = z then (columnWeight D γ α o : ℂ) else 0) ∧
  (∀ γ : D.Lab, roots D γ b = ∅ → ∀ o : Out D, F γ (physical D c γ o) (fun _ => false) = 0)

end GL2QFT.Circuits.Exceptional


