-- Prove2me | Definitions.hex_65.hex_73.Def_dusart_mesh_upper_group608
-- name    : dusart_mesh_upper_group608
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:37.31309+00:00
-- url     : https://prove2.me/theorems/65730cf5-3e3d-49dc-b11e-f098cc0583ae
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_59.hex_f8.Def_dusart_mesh_upper_group608_part00
import Definitions.hex_a3.hex_d2.Def_dusart_mesh_upper_group608_part01
import Definitions.hex_f4.hex_18.Def_dusart_mesh_upper_group608_part02
import Definitions.hex_9b.hex_ef.Def_dusart_mesh_upper_group608_part03
import Definitions.hex_f7.hex_3b.Def_dusart_mesh_upper_group608_part04
import Definitions.hex_0f.hex_b3.Def_dusart_mesh_upper_group608_part05
import Definitions.hex_6f.hex_a7.Def_dusart_mesh_upper_group608_part06
import Definitions.hex_c6.hex_5f.Def_dusart_mesh_upper_group608_part07
import Definitions.hex_60.hex_90.Def_dusart_mesh_upper_group608_part08
import Definitions.hex_c6.hex_ab.Def_dusart_mesh_upper_group608_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g608 : DusartNumeric.GenericSpec 8589271296 8606048512 8589207500287043 8605992364489636 := by
 intro S step compose
 exact (compose (g608_part0 S step @compose) (compose (g608_part1 S step @compose) (compose (g608_part2 S step @compose) (compose (g608_part3 S step @compose) (compose (g608_part4 S step @compose) (compose (g608_part5 S step @compose) (compose (g608_part6 S step @compose) (compose (g608_part7 S step @compose) (compose (g608_part8 S step @compose) (g608_part9 S step @compose))))))))))
end DusartFinitePlain


