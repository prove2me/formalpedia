-- Prove2me | solution 2 for FD1D.BellmanCertificate.eval1_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:07.137748+00:00
-- url     : https://prove2.me/submissions/bfdbcdf4-b83c-414d-95ee-ceec824da00f

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option maxHeartbeats 120000
theorem solution (z : ℝ) : eval1 0 z = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
