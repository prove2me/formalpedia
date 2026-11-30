-- Prove2me | Definitions.hex_74.hex_6a.Def_dusart_mesh_upper_group615
-- name    : dusart_mesh_upper_group615
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:47.555991+00:00
-- url     : https://prove2.me/theorems/746ad7af-84f8-46f9-8b26-11ab159dbfe7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_14.hex_5b.Def_dusart_mesh_upper_group615_part00
import Definitions.hex_73.hex_ac.Def_dusart_mesh_upper_group615_part01
import Definitions.hex_04.hex_af.Def_dusart_mesh_upper_group615_part02
import Definitions.hex_af.hex_cd.Def_dusart_mesh_upper_group615_part03
import Definitions.hex_10.hex_0f.Def_dusart_mesh_upper_group615_part04
import Definitions.hex_d3.hex_f6.Def_dusart_mesh_upper_group615_part05
import Definitions.hex_1e.hex_54.Def_dusart_mesh_upper_group615_part06
import Definitions.hex_38.hex_36.Def_dusart_mesh_upper_group615_part07
import Definitions.hex_c2.hex_0f.Def_dusart_mesh_upper_group615_part08
import Definitions.hex_75.hex_21.Def_dusart_mesh_upper_group615_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g615 : DusartNumeric.GenericSpec 8706711808 8723489024 8706630791276766 8723415837193694 := by
 intro S step compose
 exact (compose (g615_part0 S step @compose) (compose (g615_part1 S step @compose) (compose (g615_part2 S step @compose) (compose (g615_part3 S step @compose) (compose (g615_part4 S step @compose) (compose (g615_part5 S step @compose) (compose (g615_part6 S step @compose) (compose (g615_part7 S step @compose) (compose (g615_part8 S step @compose) (g615_part9 S step @compose))))))))))
end DusartFinitePlain


