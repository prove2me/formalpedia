-- Prove2me | Definitions.hex_60.hex_8c.Def_dusart_mesh_upper_group278
-- name    : dusart_mesh_upper_group278
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:12:28.115021+00:00
-- url     : https://prove2.me/theorems/608cd915-52d3-406d-a115-cdd6b7d92527
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e5.hex_8c.Def_dusart_mesh_upper_group278_part00
import Definitions.hex_e3.hex_50.Def_dusart_mesh_upper_group278_part01
import Definitions.hex_96.hex_de.Def_dusart_mesh_upper_group278_part02
import Definitions.hex_69.hex_b3.Def_dusart_mesh_upper_group278_part03
import Definitions.hex_ac.hex_43.Def_dusart_mesh_upper_group278_part04
import Definitions.hex_18.hex_b4.Def_dusart_mesh_upper_group278_part05
import Definitions.hex_ce.hex_4c.Def_dusart_mesh_upper_group278_part06
import Definitions.hex_86.hex_3f.Def_dusart_mesh_upper_group278_part07
import Definitions.hex_e6.hex_58.Def_dusart_mesh_upper_group278_part08
import Definitions.hex_07.hex_99.Def_dusart_mesh_upper_group278_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g278 : DusartNumeric.GenericSpec 3052790016 3069567232 3052731016862277 3069515260158200 := by
 intro S step compose
 exact (compose (g278_part0 S step @compose) (compose (g278_part1 S step @compose) (compose (g278_part2 S step @compose) (compose (g278_part3 S step @compose) (compose (g278_part4 S step @compose) (compose (g278_part5 S step @compose) (compose (g278_part6 S step @compose) (compose (g278_part7 S step @compose) (compose (g278_part8 S step @compose) (g278_part9 S step @compose))))))))))
end DusartFinitePlain


