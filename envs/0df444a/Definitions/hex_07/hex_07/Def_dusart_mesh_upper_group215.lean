-- Prove2me | Definitions.hex_07.hex_07.Def_dusart_mesh_upper_group215
-- name    : dusart_mesh_upper_group215
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:01:26.537012+00:00
-- url     : https://prove2.me/theorems/07072434-a4c0-47f6-9038-eda00264128d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d3.hex_c8.Def_dusart_mesh_upper_group215_part00
import Definitions.hex_a3.hex_32.Def_dusart_mesh_upper_group215_part01
import Definitions.hex_0c.hex_6c.Def_dusart_mesh_upper_group215_part02
import Definitions.hex_1c.hex_e9.Def_dusart_mesh_upper_group215_part03
import Definitions.hex_6a.hex_6f.Def_dusart_mesh_upper_group215_part04
import Definitions.hex_4a.hex_03.Def_dusart_mesh_upper_group215_part05
import Definitions.hex_f4.hex_d0.Def_dusart_mesh_upper_group215_part06
import Definitions.hex_ba.hex_de.Def_dusart_mesh_upper_group215_part07
import Definitions.hex_5b.hex_38.Def_dusart_mesh_upper_group215_part08
import Definitions.hex_a9.hex_3e.Def_dusart_mesh_upper_group215_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g215 : DusartNumeric.GenericSpec 1995825408 2012602624 1995777328891693 2012559844707170 := by
 intro S step compose
 exact (compose (g215_part0 S step @compose) (compose (g215_part1 S step @compose) (compose (g215_part2 S step @compose) (compose (g215_part3 S step @compose) (compose (g215_part4 S step @compose) (compose (g215_part5 S step @compose) (compose (g215_part6 S step @compose) (compose (g215_part7 S step @compose) (compose (g215_part8 S step @compose) (g215_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g215


