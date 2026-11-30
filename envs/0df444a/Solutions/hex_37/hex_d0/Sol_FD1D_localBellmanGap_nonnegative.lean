-- Prove2me | solution 1 for FD1D.localBellmanGap_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:46:26.909219+00:00
-- url     : https://prove2.me/submissions/0c90ff0e-c308-48e8-a4e0-0d099b338069

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_f3.hex_e2.Thm_FD1D_normalizedResidual_nonnegative
import Theorems.hex_8e.hex_fe.Thm_FD1D_localBellmanGap_eq

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {h s r v w : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2)
    (hw : w ^ 2 = normalizedW s v) :
    0 ≤ localBellmanGap h s r v w := by
  rw [localBellmanGap_eq hw]
  exact mul_nonneg (sq_nonneg h)
    (normalizedResidual_nonnegative hs hrLower hrUpper hv hvUpper)
end FD1D
