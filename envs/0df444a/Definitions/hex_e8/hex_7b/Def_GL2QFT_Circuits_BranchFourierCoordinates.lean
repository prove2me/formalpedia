-- Prove2me | Definitions.hex_e8.hex_7b.Def_GL2QFT_Circuits_BranchFourierCoordinates
-- name    : GL2QFT_Circuits_BranchFourierCoordinates
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T02:13:11.715208+00:00
-- url     : https://prove2.me/theorems/e87bdf39-be5a-41d5-a0b9-81b060ab212a
-- title:
--   Cyclic input and frequency coordinates for the two torus Fourier branches
-- statement:
--   The split branch uses exponent labels modulo $q-1$. The norm-one branch uses the generator $h/h^q$, with input exponent $\log_h(r^{-1})/(q-1)$ and output frequency $(\theta-\theta_0)/(q-1)$ modulo $q+1$. Both branches retain the central character label $\gamma$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573v2, Section 6.5 and Definition 6.19.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

noncomputable section
open Classical GL2QFT.Supplement.AGammaGates QAlgorithms
namespace GL2QFT.Circuits

/-- The exponent register for the split torus and the norm-one torus. -/
abbrev BranchExponent (D : FieldData) := D.Lab ⊕ ZMod (D.q + 1)

/-- Both cyclic exponents use the same binary width. The branch tag selects their modulus. -/
def branchExponentCode (D : FieldData) :=
  appendCode (zmodCode D.labW (D.q-1))
    (sumCode (zmodCode D.labW (D.q-1)) (zmodCode D.labW (D.q+1)))

/-- On a norm-one input, the inverse ratio is a power of h^(q-1).
The quotient is the exponent for the generator h/h^q. -/
def branchSourceIndex (D : FieldData) (p : D.Lab × BranchSrc D) : D.Lab × BranchExponent D :=
  (p.1, if p.2.val.1 then
    .inr ((D.dlog2 (p.2.val.2)⁻¹ / (D.q - 1) : ℕ) : ZMod (D.q + 1))
   else
    .inl ((D.dlog (((AdjoinRoot.modByMonicHom D.F_monic) p.2.val.2).coeff 0) : ℕ) : D.Lab))

/-- Subtract the fixed lift of gamma before dividing the extension character exponent by q-1. -/
def branchFrequencyIndex (D : FieldData) (p : BranchPair D) : D.Lab × BranchExponent D :=
  (p.1, match p.2 with
    | .inl δ => .inl δ
    | .inr θ => .inr (((θ.1 - theta0Lab D p.1).val / (D.q - 1) : ℕ) : ZMod (D.q + 1)))

end GL2QFT.Circuits


