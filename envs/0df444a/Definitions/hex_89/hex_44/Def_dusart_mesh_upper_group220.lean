-- Prove2me | Definitions.hex_89.hex_44.Def_dusart_mesh_upper_group220
-- name    : dusart_mesh_upper_group220
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:06.925629+00:00
-- url     : https://prove2.me/theorems/89445e06-52a8-4d97-8c69-7cc3f38b6989
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c4.hex_ee.Def_dusart_mesh_upper_group220_part00
import Definitions.hex_53.hex_d8.Def_dusart_mesh_upper_group220_part01
import Definitions.hex_cd.hex_59.Def_dusart_mesh_upper_group220_part02
import Definitions.hex_b3.hex_26.Def_dusart_mesh_upper_group220_part03
import Definitions.hex_cb.hex_b4.Def_dusart_mesh_upper_group220_part04
import Definitions.hex_dc.hex_07.Def_dusart_mesh_upper_group220_part05
import Definitions.hex_e8.hex_c1.Def_dusart_mesh_upper_group220_part06
import Definitions.hex_e9.hex_09.Def_dusart_mesh_upper_group220_part07
import Definitions.hex_01.hex_4b.Def_dusart_mesh_upper_group220_part08
import Definitions.hex_ec.hex_e9.Def_dusart_mesh_upper_group220_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g220 : DusartNumeric.GenericSpec 2079711488 2096488704 2079664521041153 2096445430583416 := by
 intro S step compose
 exact (compose (g220_part0 S step @compose) (compose (g220_part1 S step @compose) (compose (g220_part2 S step @compose) (compose (g220_part3 S step @compose) (compose (g220_part4 S step @compose) (compose (g220_part5 S step @compose) (compose (g220_part6 S step @compose) (compose (g220_part7 S step @compose) (compose (g220_part8 S step @compose) (g220_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g220


