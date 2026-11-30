-- Prove2me | Definitions.hex_9a.hex_8f.Def_dusart_mesh_upper_group521
-- name    : dusart_mesh_upper_group521
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:10.994988+00:00
-- url     : https://prove2.me/theorems/9a8f84d3-ad78-4c35-a47b-d2e7408c9175
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e3.hex_63.Def_dusart_mesh_upper_group521_part00
import Definitions.hex_0a.hex_bc.Def_dusart_mesh_upper_group521_part01
import Definitions.hex_99.hex_d7.Def_dusart_mesh_upper_group521_part02
import Definitions.hex_66.hex_1d.Def_dusart_mesh_upper_group521_part03
import Definitions.hex_ac.hex_80.Def_dusart_mesh_upper_group521_part04
import Definitions.hex_2d.hex_52.Def_dusart_mesh_upper_group521_part05
import Definitions.hex_26.hex_a4.Def_dusart_mesh_upper_group521_part06
import Definitions.hex_49.hex_58.Def_dusart_mesh_upper_group521_part07
import Definitions.hex_f0.hex_08.Def_dusart_mesh_upper_group521_part08
import Definitions.hex_b5.hex_f6.Def_dusart_mesh_upper_group521_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g521 : DusartNumeric.GenericSpec 7129653504 7146430720 7129598440326867 7146367101927397 := by
 intro S step compose
 exact (compose (g521_part0 S step @compose) (compose (g521_part1 S step @compose) (compose (g521_part2 S step @compose) (compose (g521_part3 S step @compose) (compose (g521_part4 S step @compose) (compose (g521_part5 S step @compose) (compose (g521_part6 S step @compose) (compose (g521_part7 S step @compose) (compose (g521_part8 S step @compose) (g521_part9 S step @compose))))))))))
end DusartFinitePlain


