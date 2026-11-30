-- Prove2me | Definitions.hex_de.hex_bd.Def_dusart_mesh_upper_group518
-- name    : dusart_mesh_upper_group518
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:13.671991+00:00
-- url     : https://prove2.me/theorems/debd74bb-bc0a-495c-9a27-da3c82df31b7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ab.hex_ae.Def_dusart_mesh_upper_group518_part00
import Definitions.hex_0d.hex_fa.Def_dusart_mesh_upper_group518_part01
import Definitions.hex_3c.hex_28.Def_dusart_mesh_upper_group518_part02
import Definitions.hex_bd.hex_e8.Def_dusart_mesh_upper_group518_part03
import Definitions.hex_c4.hex_90.Def_dusart_mesh_upper_group518_part04
import Definitions.hex_5c.hex_3a.Def_dusart_mesh_upper_group518_part05
import Definitions.hex_c3.hex_66.Def_dusart_mesh_upper_group518_part06
import Definitions.hex_ef.hex_ec.Def_dusart_mesh_upper_group518_part07
import Definitions.hex_b3.hex_06.Def_dusart_mesh_upper_group518_part08
import Definitions.hex_8b.hex_23.Def_dusart_mesh_upper_group518_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g518 : DusartNumeric.GenericSpec 7079321856 7096099072 7079266111080321 7096043742345570 := by
 intro S step compose
 exact (compose (g518_part0 S step @compose) (compose (g518_part1 S step @compose) (compose (g518_part2 S step @compose) (compose (g518_part3 S step @compose) (compose (g518_part4 S step @compose) (compose (g518_part5 S step @compose) (compose (g518_part6 S step @compose) (compose (g518_part7 S step @compose) (compose (g518_part8 S step @compose) (g518_part9 S step @compose))))))))))
end DusartFinitePlain


