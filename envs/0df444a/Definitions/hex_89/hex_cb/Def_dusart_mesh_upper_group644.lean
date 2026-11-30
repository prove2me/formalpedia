-- Prove2me | Definitions.hex_89.hex_cb.Def_dusart_mesh_upper_group644
-- name    : dusart_mesh_upper_group644
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:07:37.172988+00:00
-- url     : https://prove2.me/theorems/89cb73ad-7b8f-4672-b7b8-09c8c8cc5fa0
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5a.hex_90.Def_dusart_mesh_upper_group644_part00
import Definitions.hex_e9.hex_7c.Def_dusart_mesh_upper_group644_part01
import Definitions.hex_14.hex_82.Def_dusart_mesh_upper_group644_part02
import Definitions.hex_7a.hex_14.Def_dusart_mesh_upper_group644_part03
import Definitions.hex_1d.hex_8b.Def_dusart_mesh_upper_group644_part04
import Definitions.hex_43.hex_6d.Def_dusart_mesh_upper_group644_part05
import Definitions.hex_ce.hex_cb.Def_dusart_mesh_upper_group644_part06
import Definitions.hex_82.hex_37.Def_dusart_mesh_upper_group644_part07
import Definitions.hex_28.hex_8e.Def_dusart_mesh_upper_group644_part08
import Definitions.hex_06.hex_c9.Def_dusart_mesh_upper_group644_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g644 : DusartNumeric.GenericSpec 9193251072 9210028288 9193124440125327 9209916104016494 := by
 intro S step compose
 exact (compose (g644_part0 S step @compose) (compose (g644_part1 S step @compose) (compose (g644_part2 S step @compose) (compose (g644_part3 S step @compose) (compose (g644_part4 S step @compose) (compose (g644_part5 S step @compose) (compose (g644_part6 S step @compose) (compose (g644_part7 S step @compose) (compose (g644_part8 S step @compose) (g644_part9 S step @compose))))))))))
end DusartFinitePlain


