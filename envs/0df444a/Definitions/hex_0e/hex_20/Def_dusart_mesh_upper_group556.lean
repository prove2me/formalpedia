-- Prove2me | Definitions.hex_0e.hex_20.Def_dusart_mesh_upper_group556
-- name    : dusart_mesh_upper_group556
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:01:56.808083+00:00
-- url     : https://prove2.me/theorems/0e20a643-4820-4b22-af69-20e223471910
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4e.hex_1c.Def_dusart_mesh_upper_group556_part00
import Definitions.hex_0f.hex_4b.Def_dusart_mesh_upper_group556_part01
import Definitions.hex_e9.hex_05.Def_dusart_mesh_upper_group556_part02
import Definitions.hex_02.hex_51.Def_dusart_mesh_upper_group556_part03
import Definitions.hex_7d.hex_85.Def_dusart_mesh_upper_group556_part04
import Definitions.hex_db.hex_d4.Def_dusart_mesh_upper_group556_part05
import Definitions.hex_2a.hex_37.Def_dusart_mesh_upper_group556_part06
import Definitions.hex_29.hex_91.Def_dusart_mesh_upper_group556_part07
import Definitions.hex_64.hex_22.Def_dusart_mesh_upper_group556_part08
import Definitions.hex_c4.hex_f6.Def_dusart_mesh_upper_group556_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g556 : DusartNumeric.GenericSpec 7716856064 7733633280 7716728124193067 7733503325757783 := by
 intro S step compose
 exact (compose (g556_part0 S step @compose) (compose (g556_part1 S step @compose) (compose (g556_part2 S step @compose) (compose (g556_part3 S step @compose) (compose (g556_part4 S step @compose) (compose (g556_part5 S step @compose) (compose (g556_part6 S step @compose) (compose (g556_part7 S step @compose) (compose (g556_part8 S step @compose) (g556_part9 S step @compose))))))))))
end DusartFinitePlain


