-- Prove2me | Definitions.hex_41.hex_57.Def_dusart_mesh_upper_group572
-- name    : dusart_mesh_upper_group572
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:57.531345+00:00
-- url     : https://prove2.me/theorems/41574759-369c-45aa-af84-6419e3b87334
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_75.hex_9a.Def_dusart_mesh_upper_group572_part00
import Definitions.hex_28.hex_23.Def_dusart_mesh_upper_group572_part01
import Definitions.hex_5a.hex_2a.Def_dusart_mesh_upper_group572_part02
import Definitions.hex_6e.hex_e4.Def_dusart_mesh_upper_group572_part03
import Definitions.hex_54.hex_9a.Def_dusart_mesh_upper_group572_part04
import Definitions.hex_9b.hex_a6.Def_dusart_mesh_upper_group572_part05
import Definitions.hex_a3.hex_e8.Def_dusart_mesh_upper_group572_part06
import Definitions.hex_1e.hex_92.Def_dusart_mesh_upper_group572_part07
import Definitions.hex_44.hex_ad.Def_dusart_mesh_upper_group572_part08
import Definitions.hex_2d.hex_0f.Def_dusart_mesh_upper_group572_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g572 : DusartNumeric.GenericSpec 7985291520 8002068736 7985186709671700 8001970729455119 := by
 intro S step compose
 exact (compose (g572_part0 S step @compose) (compose (g572_part1 S step @compose) (compose (g572_part2 S step @compose) (compose (g572_part3 S step @compose) (compose (g572_part4 S step @compose) (compose (g572_part5 S step @compose) (compose (g572_part6 S step @compose) (compose (g572_part7 S step @compose) (compose (g572_part8 S step @compose) (g572_part9 S step @compose))))))))))
end DusartFinitePlain


