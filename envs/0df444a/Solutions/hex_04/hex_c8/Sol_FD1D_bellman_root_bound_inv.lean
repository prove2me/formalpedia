-- Prove2me | solution 1 for FD1D.bellman_root_bound_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:32.634092+00:00
-- url     : https://prove2.me/submissions/15a3ba83-6fa4-4ce4-bbac-0eb931e21ffd

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_f5.hex_37.Thm_FD1D_bellman_root_bound

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {m y : ℝ} (hm : 0 < m) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -1 / (3 * m ^ 2) ≤ B (1 / m) 0 y := by
  have h := bellman_root_bound (h := 1 / m) hy0 hy1
  calc
    -1 / (3 * m ^ 2) = -((1 / m) ^ 2) / 3 := by
      field_simp
    _ ≤ B (1 / m) 0 y := h
end FD1D
