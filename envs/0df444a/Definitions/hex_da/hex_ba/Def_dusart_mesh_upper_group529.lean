-- Prove2me | Definitions.hex_da.hex_ba.Def_dusart_mesh_upper_group529
-- name    : dusart_mesh_upper_group529
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:57:16.43969+00:00
-- url     : https://prove2.me/theorems/dabab14e-2add-497a-8437-1462a27c37cd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f9.hex_cc.Def_dusart_mesh_upper_group529_part00
import Definitions.hex_cf.hex_ff.Def_dusart_mesh_upper_group529_part01
import Definitions.hex_01.hex_a8.Def_dusart_mesh_upper_group529_part02
import Definitions.hex_dc.hex_37.Def_dusart_mesh_upper_group529_part03
import Definitions.hex_c7.hex_b3.Def_dusart_mesh_upper_group529_part04
import Definitions.hex_d7.hex_46.Def_dusart_mesh_upper_group529_part05
import Definitions.hex_d0.hex_23.Def_dusart_mesh_upper_group529_part06
import Definitions.hex_5b.hex_6d.Def_dusart_mesh_upper_group529_part07
import Definitions.hex_e3.hex_0e.Def_dusart_mesh_upper_group529_part08
import Definitions.hex_9a.hex_da.Def_dusart_mesh_upper_group529_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g529 : DusartNumeric.GenericSpec 7263871232 7280648448 7263785038774394 7280565266332884 := by
 intro S step compose
 exact (compose (g529_part0 S step @compose) (compose (g529_part1 S step @compose) (compose (g529_part2 S step @compose) (compose (g529_part3 S step @compose) (compose (g529_part4 S step @compose) (compose (g529_part5 S step @compose) (compose (g529_part6 S step @compose) (compose (g529_part7 S step @compose) (compose (g529_part8 S step @compose) (g529_part9 S step @compose))))))))))
end DusartFinitePlain


