-- Prove2me | Definitions.hex_59.hex_7e.Def_dusart_mesh_upper_group586
-- name    : dusart_mesh_upper_group586
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:00:31.956154+00:00
-- url     : https://prove2.me/theorems/597ec19b-ac6a-436b-8d86-22673759fc53
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_26.hex_a6.Def_dusart_mesh_upper_group586_part00
import Definitions.hex_3a.hex_7c.Def_dusart_mesh_upper_group586_part01
import Definitions.hex_b4.hex_29.Def_dusart_mesh_upper_group586_part02
import Definitions.hex_f8.hex_ff.Def_dusart_mesh_upper_group586_part03
import Definitions.hex_ae.hex_39.Def_dusart_mesh_upper_group586_part04
import Definitions.hex_f2.hex_8a.Def_dusart_mesh_upper_group586_part05
import Definitions.hex_80.hex_c5.Def_dusart_mesh_upper_group586_part06
import Definitions.hex_37.hex_10.Def_dusart_mesh_upper_group586_part07
import Definitions.hex_d2.hex_f7.Def_dusart_mesh_upper_group586_part08
import Definitions.hex_84.hex_aa.Def_dusart_mesh_upper_group586_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g586 : DusartNumeric.GenericSpec 8220172544 8236949760 8220093561176692 8236871203680428 := by
 intro S step compose
 exact (compose (g586_part0 S step @compose) (compose (g586_part1 S step @compose) (compose (g586_part2 S step @compose) (compose (g586_part3 S step @compose) (compose (g586_part4 S step @compose) (compose (g586_part5 S step @compose) (compose (g586_part6 S step @compose) (compose (g586_part7 S step @compose) (compose (g586_part8 S step @compose) (g586_part9 S step @compose))))))))))
end DusartFinitePlain


