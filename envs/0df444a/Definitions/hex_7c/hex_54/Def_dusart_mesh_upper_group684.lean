-- Prove2me | Definitions.hex_7c.hex_54.Def_dusart_mesh_upper_group684
-- name    : dusart_mesh_upper_group684
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:17:04.110514+00:00
-- url     : https://prove2.me/theorems/7c542c7a-64e5-4f1c-86a9-942d003654c7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b3.hex_06.Def_dusart_mesh_upper_group684_part00
import Definitions.hex_fb.hex_92.Def_dusart_mesh_upper_group684_part01
import Definitions.hex_5a.hex_e1.Def_dusart_mesh_upper_group684_part02
import Definitions.hex_8b.hex_a0.Def_dusart_mesh_upper_group684_part03
import Definitions.hex_6c.hex_6a.Def_dusart_mesh_upper_group684_part04
import Definitions.hex_92.hex_35.Def_dusart_mesh_upper_group684_part05
import Definitions.hex_a5.hex_a4.Def_dusart_mesh_upper_group684_part06
import Definitions.hex_5c.hex_12.Def_dusart_mesh_upper_group684_part07
import Definitions.hex_21.hex_96.Def_dusart_mesh_upper_group684_part08
import Definitions.hex_eb.hex_f1.Def_dusart_mesh_upper_group684_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g684 : DusartNumeric.GenericSpec 9864339712 9881116928 9864286328256780 9881059391587552 := by
 intro S step compose
 exact (compose (g684_part0 S step @compose) (compose (g684_part1 S step @compose) (compose (g684_part2 S step @compose) (compose (g684_part3 S step @compose) (compose (g684_part4 S step @compose) (compose (g684_part5 S step @compose) (compose (g684_part6 S step @compose) (compose (g684_part7 S step @compose) (compose (g684_part8 S step @compose) (g684_part9 S step @compose))))))))))
end DusartFinitePlain


