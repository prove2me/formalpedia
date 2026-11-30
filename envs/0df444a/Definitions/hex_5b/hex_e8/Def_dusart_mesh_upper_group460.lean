-- Prove2me | Definitions.hex_5b.hex_e8.Def_dusart_mesh_upper_group460
-- name    : dusart_mesh_upper_group460
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:08.01101+00:00
-- url     : https://prove2.me/theorems/5be801b6-0c89-47f0-a321-380b7f6eaf6d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ea.hex_dd.Def_dusart_mesh_upper_group460_part00
import Definitions.hex_76.hex_f4.Def_dusart_mesh_upper_group460_part01
import Definitions.hex_f9.hex_75.Def_dusart_mesh_upper_group460_part02
import Definitions.hex_69.hex_bb.Def_dusart_mesh_upper_group460_part03
import Definitions.hex_ae.hex_26.Def_dusart_mesh_upper_group460_part04
import Definitions.hex_26.hex_a2.Def_dusart_mesh_upper_group460_part05
import Definitions.hex_54.hex_a3.Def_dusart_mesh_upper_group460_part06
import Definitions.hex_88.hex_89.Def_dusart_mesh_upper_group460_part07
import Definitions.hex_2c.hex_35.Def_dusart_mesh_upper_group460_part08
import Definitions.hex_27.hex_77.Def_dusart_mesh_upper_group460_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g460 : DusartNumeric.GenericSpec 6106243328 6123020544 6106171407131418 6122943390771179 := by
 intro S step compose
 exact (compose (g460_part0 S step @compose) (compose (g460_part1 S step @compose) (compose (g460_part2 S step @compose) (compose (g460_part3 S step @compose) (compose (g460_part4 S step @compose) (compose (g460_part5 S step @compose) (compose (g460_part6 S step @compose) (compose (g460_part7 S step @compose) (compose (g460_part8 S step @compose) (g460_part9 S step @compose))))))))))
end DusartFinitePlain


