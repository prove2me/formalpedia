-- Prove2me | Definitions.hex_99.hex_c6.Def_dusart_mesh_upper_group597
-- name    : dusart_mesh_upper_group597
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:25.198934+00:00
-- url     : https://prove2.me/theorems/99c6edd2-d04a-4730-bc1e-53ccbdb58684
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_84.hex_1d.Def_dusart_mesh_upper_group597_part00
import Definitions.hex_a9.hex_98.Def_dusart_mesh_upper_group597_part01
import Definitions.hex_b7.hex_bc.Def_dusart_mesh_upper_group597_part02
import Definitions.hex_8f.hex_5f.Def_dusart_mesh_upper_group597_part03
import Definitions.hex_48.hex_9c.Def_dusart_mesh_upper_group597_part04
import Definitions.hex_d3.hex_a6.Def_dusart_mesh_upper_group597_part05
import Definitions.hex_fc.hex_65.Def_dusart_mesh_upper_group597_part06
import Definitions.hex_b6.hex_b7.Def_dusart_mesh_upper_group597_part07
import Definitions.hex_16.hex_8e.Def_dusart_mesh_upper_group597_part08
import Definitions.hex_8c.hex_27.Def_dusart_mesh_upper_group597_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g597 : DusartNumeric.GenericSpec 8404721920 8421499136 8404655156748157 8421428667497443 := by
 intro S step compose
 exact (compose (g597_part0 S step @compose) (compose (g597_part1 S step @compose) (compose (g597_part2 S step @compose) (compose (g597_part3 S step @compose) (compose (g597_part4 S step @compose) (compose (g597_part5 S step @compose) (compose (g597_part6 S step @compose) (compose (g597_part7 S step @compose) (compose (g597_part8 S step @compose) (g597_part9 S step @compose))))))))))
end DusartFinitePlain


