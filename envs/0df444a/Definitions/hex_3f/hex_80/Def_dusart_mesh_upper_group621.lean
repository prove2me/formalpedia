-- Prove2me | Definitions.hex_3f.hex_80.Def_dusart_mesh_upper_group621
-- name    : dusart_mesh_upper_group621
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:56.39876+00:00
-- url     : https://prove2.me/theorems/3f80c8b4-6562-4c92-8092-00436d7bed41
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_15.hex_60.Def_dusart_mesh_upper_group621_part00
import Definitions.hex_a3.hex_2d.Def_dusart_mesh_upper_group621_part01
import Definitions.hex_97.hex_35.Def_dusart_mesh_upper_group621_part02
import Definitions.hex_56.hex_45.Def_dusart_mesh_upper_group621_part03
import Definitions.hex_26.hex_e8.Def_dusart_mesh_upper_group621_part04
import Definitions.hex_94.hex_4b.Def_dusart_mesh_upper_group621_part05
import Definitions.hex_62.hex_88.Def_dusart_mesh_upper_group621_part06
import Definitions.hex_43.hex_cc.Def_dusart_mesh_upper_group621_part07
import Definitions.hex_0d.hex_e3.Def_dusart_mesh_upper_group621_part08
import Definitions.hex_24.hex_59.Def_dusart_mesh_upper_group621_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g621 : DusartNumeric.GenericSpec 8807375104 8824152320 8807289664224359 8824060254996405 := by
 intro S step compose
 exact (compose (g621_part0 S step @compose) (compose (g621_part1 S step @compose) (compose (g621_part2 S step @compose) (compose (g621_part3 S step @compose) (compose (g621_part4 S step @compose) (compose (g621_part5 S step @compose) (compose (g621_part6 S step @compose) (compose (g621_part7 S step @compose) (compose (g621_part8 S step @compose) (g621_part9 S step @compose))))))))))
end DusartFinitePlain


