-- Prove2me | Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
-- name    : HKOT23_MomentEstimator
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T17:36:09.346251+00:00
-- url     : https://prove2.me/theorems/c0e8dfea-0d64-453b-9180-b9aa8c9394c3
-- title:
--   Linear tomography estimator
-- statement:
--   The column projector of a matrix V is the outer product of its selected column with its conjugate. For m measured columns, the linear estimator is (d+1)/m times their projector sum, minus the identity. This definition supplies no distribution or concentration guarantee; m=0 follows the total division convention and is excluded in trace-normalization results.
-- source:
--   Haah--Kothari--O'Donnell--Tang, arXiv:2302.14066v2, Appendix C, pp. 39-40, Eqs. (103), (110)-(111); BHH16 Definition 1 and Eqs. (4)-(6). https://arxiv.org/pdf/2302.14066v2

import Mathlib

set_option autoImplicit false
noncomputable section

namespace HKOT23

/-- Rank-one projector associated with column j of a measurement unitary V.
The corresponding measurement applies V-adjoint before reading the basis. -/
def columnProjector {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (fun i => V i j) (fun i => star (V i j))

/-- Linear estimator in HKOT23 C.1, Eq. (103). Its statistical analysis uses
positive sample count; this definition alone imposes no sampling law. -/
def linearEstimate {d m : ℕ} (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (J : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℝ)+1)/(m : ℝ)) • (∑ t, columnProjector (V t) (J t)) - 1

end HKOT23


