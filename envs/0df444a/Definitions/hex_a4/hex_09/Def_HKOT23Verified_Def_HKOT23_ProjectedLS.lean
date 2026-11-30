-- Prove2me | Definitions.hex_a4.hex_09.Def_HKOT23Verified_Def_HKOT23_ProjectedLS
-- name    : HKOT23Verified_Def_HKOT23_ProjectedLS
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:34.684341+00:00
-- url     : https://prove2.me/theorems/a4095431-4a97-4b3d-bb8e-9e55f6b82237
-- title:
--   Projected least-squares reconstruction
-- statement:
--   For a Hermitian matrix L and a real threshold x, the projected least-squares matrix is obtained in an orthonormal eigenbasis of L by replacing each eigenvalue λ with max(0,λ−x). Trace normalization is a separate equation on x. This is the spectral formula of GKKT20 Eq. (29), used in HKOT23 Section 2.1.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
section
set_option autoImplicit false
noncomputable section

namespace HKOT23.GKKT

/-- Spectral threshold formula for projected least squares in GKKT20,
Eq. (29) (also Eq. (11)), used in HKOT23 Section 2.1. The threshold must
satisfy the trace-normalization equation; that is not built into this map. -/
def projectedLS {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (threshold : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Unitary.conjStarAlgAut ℂ _ hL.eigenvectorUnitary
    (Matrix.diagonal (fun i => ((max 0 (hL.eigenvalues i-threshold) : ℝ) : ℂ)))

end HKOT23.GKKT

end


