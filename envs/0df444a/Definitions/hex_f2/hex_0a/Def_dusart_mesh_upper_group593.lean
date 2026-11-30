-- Prove2me | Definitions.hex_f2.hex_0a.Def_dusart_mesh_upper_group593
-- name    : dusart_mesh_upper_group593
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:47.686182+00:00
-- url     : https://prove2.me/theorems/f20a602a-c86e-4114-b89e-d926743f087a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_37.hex_8a.Def_dusart_mesh_upper_group593_part00
import Definitions.hex_fa.hex_84.Def_dusart_mesh_upper_group593_part01
import Definitions.hex_10.hex_8f.Def_dusart_mesh_upper_group593_part02
import Definitions.hex_cb.hex_c7.Def_dusart_mesh_upper_group593_part03
import Definitions.hex_73.hex_19.Def_dusart_mesh_upper_group593_part04
import Definitions.hex_e4.hex_f6.Def_dusart_mesh_upper_group593_part05
import Definitions.hex_66.hex_d4.Def_dusart_mesh_upper_group593_part06
import Definitions.hex_71.hex_c9.Def_dusart_mesh_upper_group593_part07
import Definitions.hex_e9.hex_88.Def_dusart_mesh_upper_group593_part08
import Definitions.hex_4c.hex_e2.Def_dusart_mesh_upper_group593_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g593 : DusartNumeric.GenericSpec 8337613056 8354390272 8337538872567224 8354319595350699 := by
 intro S step compose
 exact (compose (g593_part0 S step @compose) (compose (g593_part1 S step @compose) (compose (g593_part2 S step @compose) (compose (g593_part3 S step @compose) (compose (g593_part4 S step @compose) (compose (g593_part5 S step @compose) (compose (g593_part6 S step @compose) (compose (g593_part7 S step @compose) (compose (g593_part8 S step @compose) (g593_part9 S step @compose))))))))))
end DusartFinitePlain


