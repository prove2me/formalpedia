-- Prove2me | Definitions.hex_73.hex_95.Def_dusart_mesh_upper_group228
-- name    : dusart_mesh_upper_group228
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:25.129335+00:00
-- url     : https://prove2.me/theorems/73957457-a4c7-40cc-8421-4de068df4c9d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6d.hex_15.Def_dusart_mesh_upper_group228_part00
import Definitions.hex_0f.hex_05.Def_dusart_mesh_upper_group228_part01
import Definitions.hex_5d.hex_60.Def_dusart_mesh_upper_group228_part02
import Definitions.hex_cd.hex_50.Def_dusart_mesh_upper_group228_part03
import Definitions.hex_0f.hex_7b.Def_dusart_mesh_upper_group228_part04
import Definitions.hex_7a.hex_d5.Def_dusart_mesh_upper_group228_part05
import Definitions.hex_33.hex_3f.Def_dusart_mesh_upper_group228_part06
import Definitions.hex_51.hex_7c.Def_dusart_mesh_upper_group228_part07
import Definitions.hex_54.hex_e1.Def_dusart_mesh_upper_group228_part08
import Definitions.hex_8f.hex_93.Def_dusart_mesh_upper_group228_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g228 : DusartNumeric.GenericSpec 2213929216 2230706432 2213878125243302 2230651299417491 := by
 intro S step compose
 exact (compose (g228_part0 S step @compose) (compose (g228_part1 S step @compose) (compose (g228_part2 S step @compose) (compose (g228_part3 S step @compose) (compose (g228_part4 S step @compose) (compose (g228_part5 S step @compose) (compose (g228_part6 S step @compose) (compose (g228_part7 S step @compose) (compose (g228_part8 S step @compose) (g228_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g228


