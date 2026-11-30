-- Prove2me | Definitions.hex_df.hex_bb.Def_dusart_mesh_upper_group681
-- name    : dusart_mesh_upper_group681
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:17:51.701433+00:00
-- url     : https://prove2.me/theorems/dfbb6330-a08a-4bcc-9b2c-e83c1df59738
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e8.hex_2b.Def_dusart_mesh_upper_group681_part00
import Definitions.hex_ff.hex_50.Def_dusart_mesh_upper_group681_part01
import Definitions.hex_75.hex_2e.Def_dusart_mesh_upper_group681_part02
import Definitions.hex_84.hex_0a.Def_dusart_mesh_upper_group681_part03
import Definitions.hex_71.hex_5f.Def_dusart_mesh_upper_group681_part04
import Definitions.hex_55.hex_84.Def_dusart_mesh_upper_group681_part05
import Definitions.hex_f8.hex_26.Def_dusart_mesh_upper_group681_part06
import Definitions.hex_81.hex_e9.Def_dusart_mesh_upper_group681_part07
import Definitions.hex_1c.hex_ba.Def_dusart_mesh_upper_group681_part08
import Definitions.hex_51.hex_ff.Def_dusart_mesh_upper_group681_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g681 : DusartNumeric.GenericSpec 9814008064 9830785280 9813961283977319 9830726043491839 := by
 intro S step compose
 exact (compose (g681_part0 S step @compose) (compose (g681_part1 S step @compose) (compose (g681_part2 S step @compose) (compose (g681_part3 S step @compose) (compose (g681_part4 S step @compose) (compose (g681_part5 S step @compose) (compose (g681_part6 S step @compose) (compose (g681_part7 S step @compose) (compose (g681_part8 S step @compose) (g681_part9 S step @compose))))))))))
end DusartFinitePlain


