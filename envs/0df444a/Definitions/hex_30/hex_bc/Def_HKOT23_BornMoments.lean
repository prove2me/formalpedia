-- Prove2me | Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
-- name    : HKOT23_BornMoments
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T17:51:30.748584+00:00
-- url     : https://prove2.me/theorems/30bcc6a3-9d1d-5cf4-8cae-eab35fa05f3f
-- title:
--   Born-weighted column moments
-- statement:
--   A column monomial is a product of selected entries of a column projector. Its finite ensemble expectation includes both explicit ensemble weights and the conditional Born probability for measuring each column. Weights are arbitrary real numbers in this algebraic definition; probability normalization must be supplied separately.
-- source:
--   Haah--Kothari--O'Donnell--Tang, arXiv:2302.14066v2, Appendix C, pp. 39-40, Eqs. (103), (110)-(111); BHH16 Definition 1 and Eqs. (4)-(6). https://arxiv.org/pdf/2302.14066v2

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator

set_option autoImplicit false
noncomputable section

namespace HKOT23

/-- Product of column-projector entries, C.1 Eq. (110). -/
def columnMonomial {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) (rows cols : Fin k → Fin d) : ℂ :=
  ∏ q, columnProjector V j (rows q) (cols q)

/-- Unitary entries are weighted by the actual single-copy Born law, as in
C.1 Eq. (111). The ensemble weights are explicit; probability normalization
is an additional property, not part of this algebraic definition. -/
def bornColumnMoment {S : Type*} [Fintype S] {d k : ℕ}
    (weights : S → ℝ) (V : S → Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) : ℂ :=
  ∑ s, (weights s : ℂ) * ∑ j,
    (Complex.normSq ((V s).conjTranspose.mulVec u.ofLp j) : ℂ) *
      columnMonomial (V s) j rows cols

end HKOT23


