-- Prove2me | Definitions.hex_6d.hex_51.Def_dusart_mesh_upper_group599
-- name    : dusart_mesh_upper_group599
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:12.001978+00:00
-- url     : https://prove2.me/theorems/6d513745-db72-4a9b-aa50-7e22318f05ae
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6f.hex_2d.Def_dusart_mesh_upper_group599_part00
import Definitions.hex_55.hex_71.Def_dusart_mesh_upper_group599_part01
import Definitions.hex_45.hex_5e.Def_dusart_mesh_upper_group599_part02
import Definitions.hex_54.hex_70.Def_dusart_mesh_upper_group599_part03
import Definitions.hex_e7.hex_a2.Def_dusart_mesh_upper_group599_part04
import Definitions.hex_a1.hex_b2.Def_dusart_mesh_upper_group599_part05
import Definitions.hex_83.hex_f5.Def_dusart_mesh_upper_group599_part06
import Definitions.hex_60.hex_a6.Def_dusart_mesh_upper_group599_part07
import Definitions.hex_d1.hex_26.Def_dusart_mesh_upper_group599_part08
import Definitions.hex_2a.hex_d2.Def_dusart_mesh_upper_group599_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g599 : DusartNumeric.GenericSpec 8438276352 8455053568 8438220073381258 8454975843539509 := by
 intro S step compose
 exact (compose (g599_part0 S step @compose) (compose (g599_part1 S step @compose) (compose (g599_part2 S step @compose) (compose (g599_part3 S step @compose) (compose (g599_part4 S step @compose) (compose (g599_part5 S step @compose) (compose (g599_part6 S step @compose) (compose (g599_part7 S step @compose) (compose (g599_part8 S step @compose) (g599_part9 S step @compose))))))))))
end DusartFinitePlain


