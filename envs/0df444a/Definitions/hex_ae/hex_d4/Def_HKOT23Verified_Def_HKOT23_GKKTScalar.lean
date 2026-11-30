-- Prove2me | Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
-- name    : HKOT23Verified_Def_HKOT23_GKKTScalar
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:35.082418+00:00
-- url     : https://prove2.me/theorems/aed4d207-822d-4187-8e01-9352596678b9
-- title:
--   Centered scalar tests for uniform-POVM concentration
-- statement:
--   For input and test vectors u,z, the centered test matrix is |z⟩⟨z|−(1+|⟨u,z⟩|²)/(d+1) times the identity. Evaluating its rescaled quadratic form on a measurement vector v gives the corresponding real scalar observation. Normalization of the vectors, centering under the Born-weighted law, and moment estimates are separate theorem hypotheses or conclusions. Source: GKKT20 Section X.D, Eq. (34).
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
section
set_option autoImplicit false
noncomputable section

namespace HKOT23.GKKT

/-- The centered test matrix B in GKKT20 Section X.D, Eq. (34), specialized
to the pure input state used in HKOT23 C.1. -/
def scalarCenter {d : ℕ} (u z : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec z.ofLp (star z.ofLp)-
    ((1+Complex.normSq (inner ℂ u z))/((d:ℝ)+1)) • 1

/-- The centered real scalar tested on a quarter-net in GKKT20. -/
def scalarObservation {d : ℕ} (u z v : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ((d:ℝ)+1)*Complex.normSq (inner ℂ z v)-(1+Complex.normSq (inner ℂ u z))

end HKOT23.GKKT

end


