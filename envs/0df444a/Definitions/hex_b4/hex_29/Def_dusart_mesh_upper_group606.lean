-- Prove2me | Definitions.hex_b4.hex_29.Def_dusart_mesh_upper_group606
-- name    : dusart_mesh_upper_group606
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:35.502984+00:00
-- url     : https://prove2.me/theorems/b4298f2a-54dc-4f44-8e09-fb0f2620e5ce
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b7.hex_06.Def_dusart_mesh_upper_group606_part00
import Definitions.hex_6a.hex_d5.Def_dusart_mesh_upper_group606_part01
import Definitions.hex_21.hex_31.Def_dusart_mesh_upper_group606_part02
import Definitions.hex_d6.hex_bc.Def_dusart_mesh_upper_group606_part03
import Definitions.hex_a8.hex_70.Def_dusart_mesh_upper_group606_part04
import Definitions.hex_24.hex_66.Def_dusart_mesh_upper_group606_part05
import Definitions.hex_2d.hex_c7.Def_dusart_mesh_upper_group606_part06
import Definitions.hex_05.hex_08.Def_dusart_mesh_upper_group606_part07
import Definitions.hex_32.hex_08.Def_dusart_mesh_upper_group606_part08
import Definitions.hex_ba.hex_32.Def_dusart_mesh_upper_group606_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g606 : DusartNumeric.GenericSpec 8555716864 8572494080 8555656350006817 8572442162285368 := by
 intro S step compose
 exact (compose (g606_part0 S step @compose) (compose (g606_part1 S step @compose) (compose (g606_part2 S step @compose) (compose (g606_part3 S step @compose) (compose (g606_part4 S step @compose) (compose (g606_part5 S step @compose) (compose (g606_part6 S step @compose) (compose (g606_part7 S step @compose) (compose (g606_part8 S step @compose) (g606_part9 S step @compose))))))))))
end DusartFinitePlain


