-- Prove2me | Definitions.hex_d8.hex_71.Def_dusart_mesh_upper_group610
-- name    : dusart_mesh_upper_group610
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:40.878988+00:00
-- url     : https://prove2.me/theorems/d87170c5-1c4b-4bc8-ae6d-860383cc372f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c2.hex_0a.Def_dusart_mesh_upper_group610_part00
import Definitions.hex_d6.hex_60.Def_dusart_mesh_upper_group610_part01
import Definitions.hex_4a.hex_6e.Def_dusart_mesh_upper_group610_part02
import Definitions.hex_ac.hex_c1.Def_dusart_mesh_upper_group610_part03
import Definitions.hex_31.hex_2a.Def_dusart_mesh_upper_group610_part04
import Definitions.hex_31.hex_ce.Def_dusart_mesh_upper_group610_part05
import Definitions.hex_50.hex_77.Def_dusart_mesh_upper_group610_part06
import Definitions.hex_5f.hex_ad.Def_dusart_mesh_upper_group610_part07
import Definitions.hex_1b.hex_84.Def_dusart_mesh_upper_group610_part08
import Definitions.hex_71.hex_60.Def_dusart_mesh_upper_group610_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g610 : DusartNumeric.GenericSpec 8622825728 8639602944 8622762531344729 8639535176784722 := by
 intro S step compose
 exact (compose (g610_part0 S step @compose) (compose (g610_part1 S step @compose) (compose (g610_part2 S step @compose) (compose (g610_part3 S step @compose) (compose (g610_part4 S step @compose) (compose (g610_part5 S step @compose) (compose (g610_part6 S step @compose) (compose (g610_part7 S step @compose) (compose (g610_part8 S step @compose) (g610_part9 S step @compose))))))))))
end DusartFinitePlain


