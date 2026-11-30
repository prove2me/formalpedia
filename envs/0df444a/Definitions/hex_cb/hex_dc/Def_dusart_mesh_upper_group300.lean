-- Prove2me | Definitions.hex_cb.hex_dc.Def_dusart_mesh_upper_group300
-- name    : dusart_mesh_upper_group300
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:18:53.751569+00:00
-- url     : https://prove2.me/theorems/cbdc4b69-2480-4600-9e7f-2de2522c91e9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_25.hex_61.Def_dusart_mesh_upper_group300_part00
import Definitions.hex_9a.hex_32.Def_dusart_mesh_upper_group300_part01
import Definitions.hex_2e.hex_ff.Def_dusart_mesh_upper_group300_part02
import Definitions.hex_1e.hex_14.Def_dusart_mesh_upper_group300_part03
import Definitions.hex_51.hex_79.Def_dusart_mesh_upper_group300_part04
import Definitions.hex_53.hex_6a.Def_dusart_mesh_upper_group300_part05
import Definitions.hex_10.hex_e4.Def_dusart_mesh_upper_group300_part06
import Definitions.hex_27.hex_51.Def_dusart_mesh_upper_group300_part07
import Definitions.hex_43.hex_ba.Def_dusart_mesh_upper_group300_part08
import Definitions.hex_7c.hex_1d.Def_dusart_mesh_upper_group300_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g300 : DusartNumeric.GenericSpec 3421888768 3438665984 3421811883562916 3438590005932055 := by
 intro S step compose
 exact (compose (g300_part0 S step @compose) (compose (g300_part1 S step @compose) (compose (g300_part2 S step @compose) (compose (g300_part3 S step @compose) (compose (g300_part4 S step @compose) (compose (g300_part5 S step @compose) (compose (g300_part6 S step @compose) (compose (g300_part7 S step @compose) (compose (g300_part8 S step @compose) (g300_part9 S step @compose))))))))))
end DusartFinitePlain


