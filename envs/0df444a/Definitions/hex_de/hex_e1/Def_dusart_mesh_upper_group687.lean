-- Prove2me | Definitions.hex_de.hex_e1.Def_dusart_mesh_upper_group687
-- name    : dusart_mesh_upper_group687
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:19:33.796985+00:00
-- url     : https://prove2.me/theorems/dee1c072-5d33-4917-95dd-2f5c503bada6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ee.hex_c7.Def_dusart_mesh_upper_group687_part00
import Definitions.hex_18.hex_9e.Def_dusart_mesh_upper_group687_part01
import Definitions.hex_2b.hex_72.Def_dusart_mesh_upper_group687_part02
import Definitions.hex_38.hex_cb.Def_dusart_mesh_upper_group687_part03
import Definitions.hex_65.hex_df.Def_dusart_mesh_upper_group687_part04
import Definitions.hex_eb.hex_87.Def_dusart_mesh_upper_group687_part05
import Definitions.hex_42.hex_fa.Def_dusart_mesh_upper_group687_part06
import Definitions.hex_5e.hex_1c.Def_dusart_mesh_upper_group687_part07
import Definitions.hex_f6.hex_f5.Def_dusart_mesh_upper_group687_part08
import Definitions.hex_05.hex_bc.Def_dusart_mesh_upper_group687_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g687 : DusartNumeric.GenericSpec 9914671360 9931448576 9914605176702541 9931397805752298 := by
 intro S step compose
 exact (compose (g687_part0 S step @compose) (compose (g687_part1 S step @compose) (compose (g687_part2 S step @compose) (compose (g687_part3 S step @compose) (compose (g687_part4 S step @compose) (compose (g687_part5 S step @compose) (compose (g687_part6 S step @compose) (compose (g687_part7 S step @compose) (compose (g687_part8 S step @compose) (g687_part9 S step @compose))))))))))
end DusartFinitePlain


