-- Prove2me | Definitions.hex_77.hex_ae.Def_dusart_mesh_upper_group331
-- name    : dusart_mesh_upper_group331
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:26:53.186734+00:00
-- url     : https://prove2.me/theorems/77ae9e7b-ec2d-4b50-aa81-e31bded828d8
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d8.hex_19.Def_dusart_mesh_upper_group331_part00
import Definitions.hex_46.hex_24.Def_dusart_mesh_upper_group331_part01
import Definitions.hex_c1.hex_a6.Def_dusart_mesh_upper_group331_part02
import Definitions.hex_1f.hex_c7.Def_dusart_mesh_upper_group331_part03
import Definitions.hex_7a.hex_f4.Def_dusart_mesh_upper_group331_part04
import Definitions.hex_40.hex_21.Def_dusart_mesh_upper_group331_part05
import Definitions.hex_d9.hex_a3.Def_dusart_mesh_upper_group331_part06
import Definitions.hex_83.hex_b9.Def_dusart_mesh_upper_group331_part07
import Definitions.hex_97.hex_f2.Def_dusart_mesh_upper_group331_part08
import Definitions.hex_fa.hex_13.Def_dusart_mesh_upper_group331_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g331 : DusartNumeric.GenericSpec 3941982464 3958759680 3941934888699100 3958718025523682 := by
 intro S step compose
 exact (compose (g331_part0 S step @compose) (compose (g331_part1 S step @compose) (compose (g331_part2 S step @compose) (compose (g331_part3 S step @compose) (compose (g331_part4 S step @compose) (compose (g331_part5 S step @compose) (compose (g331_part6 S step @compose) (compose (g331_part7 S step @compose) (compose (g331_part8 S step @compose) (g331_part9 S step @compose))))))))))
end DusartFinitePlain


