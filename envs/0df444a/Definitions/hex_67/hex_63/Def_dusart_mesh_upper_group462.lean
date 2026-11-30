-- Prove2me | Definitions.hex_67.hex_63.Def_dusart_mesh_upper_group462
-- name    : dusart_mesh_upper_group462
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:29.828083+00:00
-- url     : https://prove2.me/theorems/67639237-a19d-4b1d-a792-d7e1c7286b6a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ab.hex_3f.Def_dusart_mesh_upper_group462_part00
import Definitions.hex_9c.hex_4e.Def_dusart_mesh_upper_group462_part01
import Definitions.hex_05.hex_a8.Def_dusart_mesh_upper_group462_part02
import Definitions.hex_80.hex_f6.Def_dusart_mesh_upper_group462_part03
import Definitions.hex_4f.hex_6d.Def_dusart_mesh_upper_group462_part04
import Definitions.hex_53.hex_56.Def_dusart_mesh_upper_group462_part05
import Definitions.hex_d2.hex_b2.Def_dusart_mesh_upper_group462_part06
import Definitions.hex_7e.hex_83.Def_dusart_mesh_upper_group462_part07
import Definitions.hex_03.hex_40.Def_dusart_mesh_upper_group462_part08
import Definitions.hex_5c.hex_20.Def_dusart_mesh_upper_group462_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g462 : DusartNumeric.GenericSpec 6139797760 6156574976 6139742675747111 6156516838438961 := by
 intro S step compose
 exact (compose (g462_part0 S step @compose) (compose (g462_part1 S step @compose) (compose (g462_part2 S step @compose) (compose (g462_part3 S step @compose) (compose (g462_part4 S step @compose) (compose (g462_part5 S step @compose) (compose (g462_part6 S step @compose) (compose (g462_part7 S step @compose) (compose (g462_part8 S step @compose) (g462_part9 S step @compose))))))))))
end DusartFinitePlain


