-- Prove2me | Definitions.hex_26.hex_8c.Def_dusart_mesh_upper_group160
-- name    : dusart_mesh_upper_group160
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:36.125834+00:00
-- url     : https://prove2.me/theorems/268cc70a-7b77-4287-a8a5-840c6e3274cb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_3b.hex_c2.Def_dusart_mesh_upper_group160_part00
import Definitions.hex_49.hex_ce.Def_dusart_mesh_upper_group160_part01
import Definitions.hex_ec.hex_be.Def_dusart_mesh_upper_group160_part02
import Definitions.hex_fc.hex_27.Def_dusart_mesh_upper_group160_part03
import Definitions.hex_11.hex_7f.Def_dusart_mesh_upper_group160_part04
import Definitions.hex_f0.hex_52.Def_dusart_mesh_upper_group160_part05
import Definitions.hex_05.hex_6e.Def_dusart_mesh_upper_group160_part06
import Definitions.hex_fc.hex_88.Def_dusart_mesh_upper_group160_part07
import Definitions.hex_ba.hex_49.Def_dusart_mesh_upper_group160_part08
import Definitions.hex_2c.hex_7e.Def_dusart_mesh_upper_group160_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g160 : DusartNumeric.GenericSpec 1073078528 1089855744 1073057150451995 1089837168716251 := by
 intro S step compose
 exact (compose (g160_part0 S step @compose) (compose (g160_part1 S step @compose) (compose (g160_part2 S step @compose) (compose (g160_part3 S step @compose) (compose (g160_part4 S step @compose) (compose (g160_part5 S step @compose) (compose (g160_part6 S step @compose) (compose (g160_part7 S step @compose) (compose (g160_part8 S step @compose) (g160_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g160


