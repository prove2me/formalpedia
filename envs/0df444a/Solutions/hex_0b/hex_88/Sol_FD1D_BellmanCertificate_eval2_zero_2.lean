-- Prove2me | solution 2 for FD1D.BellmanCertificate.eval2_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:07.321181+00:00
-- url     : https://prove2.me/submissions/07acbbec-7d1f-4947-8422-0288a293ae96

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option maxHeartbeats 120000
theorem solution (v z : ℝ) : eval2 0 v z = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
