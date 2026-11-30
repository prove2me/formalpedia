-- Prove2me | Definitions.hex_8d.hex_89.Def_dusart_mesh_upper_group512
-- name    : dusart_mesh_upper_group512
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:15.778979+00:00
-- url     : https://prove2.me/theorems/8d89e730-e00d-4f48-955f-bd1f45a9b32b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1f.hex_3f.Def_dusart_mesh_upper_group512_part00
import Definitions.hex_b2.hex_b4.Def_dusart_mesh_upper_group512_part01
import Definitions.hex_35.hex_6d.Def_dusart_mesh_upper_group512_part02
import Definitions.hex_04.hex_72.Def_dusart_mesh_upper_group512_part03
import Definitions.hex_52.hex_38.Def_dusart_mesh_upper_group512_part04
import Definitions.hex_33.hex_c4.Def_dusart_mesh_upper_group512_part05
import Definitions.hex_90.hex_a7.Def_dusart_mesh_upper_group512_part06
import Definitions.hex_c7.hex_62.Def_dusart_mesh_upper_group512_part07
import Definitions.hex_1d.hex_44.Def_dusart_mesh_upper_group512_part08
import Definitions.hex_76.hex_de.Def_dusart_mesh_upper_group512_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g512 : DusartNumeric.GenericSpec 6978658560 6995435776 6978574684952288 6995361841341925 := by
 intro S step compose
 exact (compose (g512_part0 S step @compose) (compose (g512_part1 S step @compose) (compose (g512_part2 S step @compose) (compose (g512_part3 S step @compose) (compose (g512_part4 S step @compose) (compose (g512_part5 S step @compose) (compose (g512_part6 S step @compose) (compose (g512_part7 S step @compose) (compose (g512_part8 S step @compose) (g512_part9 S step @compose))))))))))
end DusartFinitePlain


