-- Prove2me | Definitions.hex_0c.hex_be.Def_dusart_mesh_upper_group253
-- name    : dusart_mesh_upper_group253
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:37.359674+00:00
-- url     : https://prove2.me/theorems/0cbe492f-760a-458a-a795-32728c75ac65
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e7.hex_a6.Def_dusart_mesh_upper_group253_part00
import Definitions.hex_60.hex_8d.Def_dusart_mesh_upper_group253_part01
import Definitions.hex_d4.hex_72.Def_dusart_mesh_upper_group253_part02
import Definitions.hex_c1.hex_d1.Def_dusart_mesh_upper_group253_part03
import Definitions.hex_65.hex_75.Def_dusart_mesh_upper_group253_part04
import Definitions.hex_b7.hex_43.Def_dusart_mesh_upper_group253_part05
import Definitions.hex_4c.hex_ac.Def_dusart_mesh_upper_group253_part06
import Definitions.hex_7d.hex_6b.Def_dusart_mesh_upper_group253_part07
import Definitions.hex_38.hex_53.Def_dusart_mesh_upper_group253_part08
import Definitions.hex_21.hex_ff.Def_dusart_mesh_upper_group253_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g253 : DusartNumeric.GenericSpec 2633359616 2650136832 2633331678533336 2650096169325133 := by
 intro S step compose
 exact (compose (g253_part0 S step @compose) (compose (g253_part1 S step @compose) (compose (g253_part2 S step @compose) (compose (g253_part3 S step @compose) (compose (g253_part4 S step @compose) (compose (g253_part5 S step @compose) (compose (g253_part6 S step @compose) (compose (g253_part7 S step @compose) (compose (g253_part8 S step @compose) (g253_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g253


