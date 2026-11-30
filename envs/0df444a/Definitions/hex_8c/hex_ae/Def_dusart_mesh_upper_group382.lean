-- Prove2me | Definitions.hex_8c.hex_ae.Def_dusart_mesh_upper_group382
-- name    : dusart_mesh_upper_group382
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:37:32.726271+00:00
-- url     : https://prove2.me/theorems/8caed295-536d-44fb-8a1b-e4ace85a0865
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6f.hex_9f.Def_dusart_mesh_upper_group382_part00
import Definitions.hex_8d.hex_de.Def_dusart_mesh_upper_group382_part01
import Definitions.hex_30.hex_a1.Def_dusart_mesh_upper_group382_part02
import Definitions.hex_5a.hex_ca.Def_dusart_mesh_upper_group382_part03
import Definitions.hex_7f.hex_ac.Def_dusart_mesh_upper_group382_part04
import Definitions.hex_c8.hex_88.Def_dusart_mesh_upper_group382_part05
import Definitions.hex_80.hex_d5.Def_dusart_mesh_upper_group382_part06
import Definitions.hex_65.hex_82.Def_dusart_mesh_upper_group382_part07
import Definitions.hex_a5.hex_5b.Def_dusart_mesh_upper_group382_part08
import Definitions.hex_82.hex_42.Def_dusart_mesh_upper_group382_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g382 : DusartNumeric.GenericSpec 4797620480 4814397696 4797564278005869 4814343416307766 := by
 intro S step compose
 exact (compose (g382_part0 S step @compose) (compose (g382_part1 S step @compose) (compose (g382_part2 S step @compose) (compose (g382_part3 S step @compose) (compose (g382_part4 S step @compose) (compose (g382_part5 S step @compose) (compose (g382_part6 S step @compose) (compose (g382_part7 S step @compose) (compose (g382_part8 S step @compose) (g382_part9 S step @compose))))))))))
end DusartFinitePlain


