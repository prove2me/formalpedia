-- Prove2me | Definitions.hex_e9.hex_38.Def_dusart_mesh_upper_group144
-- name    : dusart_mesh_upper_group144
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:22.49321+00:00
-- url     : https://prove2.me/theorems/e938005e-e748-47bd-9c69-9735f54dbc44
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5d.hex_f0.Def_dusart_mesh_upper_group144_part00
import Definitions.hex_9e.hex_97.Def_dusart_mesh_upper_group144_part01
import Definitions.hex_70.hex_62.Def_dusart_mesh_upper_group144_part02
import Definitions.hex_0c.hex_aa.Def_dusart_mesh_upper_group144_part03
import Definitions.hex_ab.hex_9e.Def_dusart_mesh_upper_group144_part04
import Definitions.hex_1b.hex_43.Def_dusart_mesh_upper_group144_part05
import Definitions.hex_a0.hex_b8.Def_dusart_mesh_upper_group144_part06
import Definitions.hex_63.hex_bd.Def_dusart_mesh_upper_group144_part07
import Definitions.hex_55.hex_ce.Def_dusart_mesh_upper_group144_part08
import Definitions.hex_83.hex_05.Def_dusart_mesh_upper_group144_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g144 : DusartNumeric.GenericSpec 804643072 821420288 804616386976479 821399771891351 := by
 intro S step compose
 exact (compose (g144_part0 S step @compose) (compose (g144_part1 S step @compose) (compose (g144_part2 S step @compose) (compose (g144_part3 S step @compose) (compose (g144_part4 S step @compose) (compose (g144_part5 S step @compose) (compose (g144_part6 S step @compose) (compose (g144_part7 S step @compose) (compose (g144_part8 S step @compose) (g144_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g144


