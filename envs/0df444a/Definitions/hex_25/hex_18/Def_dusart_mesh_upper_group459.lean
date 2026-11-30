-- Prove2me | Definitions.hex_25.hex_18.Def_dusart_mesh_upper_group459
-- name    : dusart_mesh_upper_group459
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:47:48.614974+00:00
-- url     : https://prove2.me/theorems/25183434-b4b1-4f36-bb02-3f52510363ab
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_27.hex_74.Def_dusart_mesh_upper_group459_part00
import Definitions.hex_28.hex_cc.Def_dusart_mesh_upper_group459_part01
import Definitions.hex_3b.hex_82.Def_dusart_mesh_upper_group459_part02
import Definitions.hex_d7.hex_15.Def_dusart_mesh_upper_group459_part03
import Definitions.hex_f9.hex_7f.Def_dusart_mesh_upper_group459_part04
import Definitions.hex_80.hex_38.Def_dusart_mesh_upper_group459_part05
import Definitions.hex_1b.hex_ea.Def_dusart_mesh_upper_group459_part06
import Definitions.hex_57.hex_b2.Def_dusart_mesh_upper_group459_part07
import Definitions.hex_1b.hex_72.Def_dusart_mesh_upper_group459_part08
import Definitions.hex_fd.hex_e8.Def_dusart_mesh_upper_group459_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g459 : DusartNumeric.GenericSpec 6089466112 6106243328 6089392974397733 6106171407131418 := by
 intro S step compose
 exact (compose (g459_part0 S step @compose) (compose (g459_part1 S step @compose) (compose (g459_part2 S step @compose) (compose (g459_part3 S step @compose) (compose (g459_part4 S step @compose) (compose (g459_part5 S step @compose) (compose (g459_part6 S step @compose) (compose (g459_part7 S step @compose) (compose (g459_part8 S step @compose) (g459_part9 S step @compose))))))))))
end DusartFinitePlain


