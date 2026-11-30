-- Prove2me | Definitions.hex_23.hex_d8.Def_HKOT23Verified_Def_HKOT23_TensorHeadTail
-- name    : HKOT23Verified_Def_HKOT23_TensorHeadTail
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:35.63839+00:00
-- url     : https://prove2.me/theorems/23d8979d-f5a0-564e-94e2-638a6876b449
-- title:
--   Separated first factor of a tensor moment
-- statement:
--   The tensor-head-tail matrix is ρ⊗B raised to tensor power p, expressed on words of length p+1 by the equivalence separating their first coordinate. This definition supplies the tensor used in the Haar calculation in GKKT20 Lemma 4; positivity and trace identities are proved separately.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
noncomputable section

namespace HKOT23.GKKT

/-- The tensor rho tensor B^(tensor p) in GKKT20's proof of Lemma 4,
indexed by words with their first coordinate separated. -/
def tensorHeadTail {d : ℕ} (rho B : Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    Matrix (Fin (p+1) → Fin d) (Fin (p+1) → Fin d) ℂ :=
  let e := Fin.consEquiv (fun _ : Fin (p+1) => Fin d)
  (Matrix.kronecker rho (IncoherentPurity.Adaptive.tensorPower B p)).submatrix e.symm e.symm

end HKOT23.GKKT

end


