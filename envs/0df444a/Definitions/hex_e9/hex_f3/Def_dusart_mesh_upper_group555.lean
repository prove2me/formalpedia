-- Prove2me | Definitions.hex_e9.hex_f3.Def_dusart_mesh_upper_group555
-- name    : dusart_mesh_upper_group555
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:57.096974+00:00
-- url     : https://prove2.me/theorems/e9f3b960-213c-4830-806a-c3a783e8183f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_04.hex_37.Def_dusart_mesh_upper_group555_part00
import Definitions.hex_2f.hex_6c.Def_dusart_mesh_upper_group555_part01
import Definitions.hex_4e.hex_04.Def_dusart_mesh_upper_group555_part02
import Definitions.hex_61.hex_d7.Def_dusart_mesh_upper_group555_part03
import Definitions.hex_96.hex_a8.Def_dusart_mesh_upper_group555_part04
import Definitions.hex_39.hex_73.Def_dusart_mesh_upper_group555_part05
import Definitions.hex_5c.hex_45.Def_dusart_mesh_upper_group555_part06
import Definitions.hex_20.hex_19.Def_dusart_mesh_upper_group555_part07
import Definitions.hex_40.hex_d0.Def_dusart_mesh_upper_group555_part08
import Definitions.hex_71.hex_af.Def_dusart_mesh_upper_group555_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g555 : DusartNumeric.GenericSpec 7700078848 7716856064 7699952748146596 7716728124193067 := by
 intro S step compose
 exact (compose (g555_part0 S step @compose) (compose (g555_part1 S step @compose) (compose (g555_part2 S step @compose) (compose (g555_part3 S step @compose) (compose (g555_part4 S step @compose) (compose (g555_part5 S step @compose) (compose (g555_part6 S step @compose) (compose (g555_part7 S step @compose) (compose (g555_part8 S step @compose) (g555_part9 S step @compose))))))))))
end DusartFinitePlain


