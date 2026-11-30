-- Prove2me | Definitions.hex_45.hex_ff.Def_dusart_mesh_upper_group612
-- name    : dusart_mesh_upper_group612
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:38.586009+00:00
-- url     : https://prove2.me/theorems/45ff29bd-b80b-4e18-a766-89dc75960dde
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6f.hex_2b.Def_dusart_mesh_upper_group612_part00
import Definitions.hex_3f.hex_9c.Def_dusart_mesh_upper_group612_part01
import Definitions.hex_5b.hex_36.Def_dusart_mesh_upper_group612_part02
import Definitions.hex_10.hex_69.Def_dusart_mesh_upper_group612_part03
import Definitions.hex_18.hex_6d.Def_dusart_mesh_upper_group612_part04
import Definitions.hex_63.hex_31.Def_dusart_mesh_upper_group612_part05
import Definitions.hex_ae.hex_fb.Def_dusart_mesh_upper_group612_part06
import Definitions.hex_19.hex_95.Def_dusart_mesh_upper_group612_part07
import Definitions.hex_3a.hex_5b.Def_dusart_mesh_upper_group612_part08
import Definitions.hex_3b.hex_cc.Def_dusart_mesh_upper_group612_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g612 : DusartNumeric.GenericSpec 8656380160 8673157376 8656310595611643 8673073751814701 := by
 intro S step compose
 exact (compose (g612_part0 S step @compose) (compose (g612_part1 S step @compose) (compose (g612_part2 S step @compose) (compose (g612_part3 S step @compose) (compose (g612_part4 S step @compose) (compose (g612_part5 S step @compose) (compose (g612_part6 S step @compose) (compose (g612_part7 S step @compose) (compose (g612_part8 S step @compose) (g612_part9 S step @compose))))))))))
end DusartFinitePlain


