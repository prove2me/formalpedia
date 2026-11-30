-- Prove2me | Definitions.hex_13.hex_ff.Def_dusart_mesh_upper_group451
-- name    : dusart_mesh_upper_group451
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:46.708433+00:00
-- url     : https://prove2.me/theorems/13ff6f4b-3546-445e-b838-246238b96d40
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e0.hex_f2.Def_dusart_mesh_upper_group451_part00
import Definitions.hex_f8.hex_46.Def_dusart_mesh_upper_group451_part01
import Definitions.hex_e7.hex_ec.Def_dusart_mesh_upper_group451_part02
import Definitions.hex_c4.hex_93.Def_dusart_mesh_upper_group451_part03
import Definitions.hex_39.hex_fe.Def_dusart_mesh_upper_group451_part04
import Definitions.hex_77.hex_d8.Def_dusart_mesh_upper_group451_part05
import Definitions.hex_15.hex_b2.Def_dusart_mesh_upper_group451_part06
import Definitions.hex_c0.hex_13.Def_dusart_mesh_upper_group451_part07
import Definitions.hex_93.hex_e8.Def_dusart_mesh_upper_group451_part08
import Definitions.hex_77.hex_de.Def_dusart_mesh_upper_group451_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g451 : DusartNumeric.GenericSpec 5955248384 5972025600 5955164138686701 5971946052504644 := by
 intro S step compose
 exact (compose (g451_part0 S step @compose) (compose (g451_part1 S step @compose) (compose (g451_part2 S step @compose) (compose (g451_part3 S step @compose) (compose (g451_part4 S step @compose) (compose (g451_part5 S step @compose) (compose (g451_part6 S step @compose) (compose (g451_part7 S step @compose) (compose (g451_part8 S step @compose) (g451_part9 S step @compose))))))))))
end DusartFinitePlain


