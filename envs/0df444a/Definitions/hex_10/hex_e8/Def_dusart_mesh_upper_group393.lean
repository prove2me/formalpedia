-- Prove2me | Definitions.hex_10.hex_e8.Def_dusart_mesh_upper_group393
-- name    : dusart_mesh_upper_group393
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:39:12.120397+00:00
-- url     : https://prove2.me/theorems/10e80deb-b63a-494d-94e9-538e4bb75817
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_3c.Def_dusart_mesh_upper_group393_part00
import Definitions.hex_f8.hex_0e.Def_dusart_mesh_upper_group393_part01
import Definitions.hex_f0.hex_c1.Def_dusart_mesh_upper_group393_part02
import Definitions.hex_54.hex_a5.Def_dusart_mesh_upper_group393_part03
import Definitions.hex_14.hex_cf.Def_dusart_mesh_upper_group393_part04
import Definitions.hex_01.hex_01.Def_dusart_mesh_upper_group393_part05
import Definitions.hex_4c.hex_46.Def_dusart_mesh_upper_group393_part06
import Definitions.hex_e2.hex_dc.Def_dusart_mesh_upper_group393_part07
import Definitions.hex_0a.hex_73.Def_dusart_mesh_upper_group393_part08
import Definitions.hex_ac.hex_88.Def_dusart_mesh_upper_group393_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g393 : DusartNumeric.GenericSpec 4982169856 4998947072 4982100447190138 4998863595651529 := by
 intro S step compose
 exact (compose (g393_part0 S step @compose) (compose (g393_part1 S step @compose) (compose (g393_part2 S step @compose) (compose (g393_part3 S step @compose) (compose (g393_part4 S step @compose) (compose (g393_part5 S step @compose) (compose (g393_part6 S step @compose) (compose (g393_part7 S step @compose) (compose (g393_part8 S step @compose) (g393_part9 S step @compose))))))))))
end DusartFinitePlain


