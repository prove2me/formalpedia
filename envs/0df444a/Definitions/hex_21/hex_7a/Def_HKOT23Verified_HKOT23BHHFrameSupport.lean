-- Prove2me | Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
-- name    : HKOT23Verified_HKOT23BHHFrameSupport
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:48.309016+00:00
-- url     : https://prove2.me/theorems/217a64da-471a-52bc-af87-01f59f256cad
-- statement:
--   For a finite Hermitian complex matrix $A$, define its support projection by conjugating the diagonal indicator of its nonzero eigenvalues back to the original basis. For a positive frame operator this is the orthogonal projection onto the span of its frame vectors. Positivity, idempotence, and quantitative approximation estimates are established separately.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23BHHFrameSupport.lean. https://arxiv.org/pdf/1208.0692v4

import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH

/-- Spectral projection onto the support of a Hermitian matrix. For a
positive frame operator this is the projection onto its nonzero spectrum. -/
noncomputable def spectralSupport {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : Matrix I I ℂ :=
  open Classical in
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1))







end HKOT23.BHH

end


