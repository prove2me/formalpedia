-- Prove2me | Definitions.hex_8a.hex_a7.Def_dusart_mesh_upper_group506
-- name    : dusart_mesh_upper_group506
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:45.008036+00:00
-- url     : https://prove2.me/theorems/8aa7e5d2-a662-4f4a-a8c1-57a77878b99e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f2.hex_56.Def_dusart_mesh_upper_group506_part00
import Definitions.hex_1b.hex_ef.Def_dusart_mesh_upper_group506_part01
import Definitions.hex_b3.hex_e0.Def_dusart_mesh_upper_group506_part02
import Definitions.hex_1f.hex_30.Def_dusart_mesh_upper_group506_part03
import Definitions.hex_ff.hex_24.Def_dusart_mesh_upper_group506_part04
import Definitions.hex_07.hex_15.Def_dusart_mesh_upper_group506_part05
import Definitions.hex_98.hex_7a.Def_dusart_mesh_upper_group506_part06
import Definitions.hex_1d.hex_0b.Def_dusart_mesh_upper_group506_part07
import Definitions.hex_53.hex_fa.Def_dusart_mesh_upper_group506_part08
import Definitions.hex_91.hex_60.Def_dusart_mesh_upper_group506_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g506 : DusartNumeric.GenericSpec 6877995264 6894772480 6877922532066369 6894688611654749 := by
 intro S step compose
 exact (compose (g506_part0 S step @compose) (compose (g506_part1 S step @compose) (compose (g506_part2 S step @compose) (compose (g506_part3 S step @compose) (compose (g506_part4 S step @compose) (compose (g506_part5 S step @compose) (compose (g506_part6 S step @compose) (compose (g506_part7 S step @compose) (compose (g506_part8 S step @compose) (g506_part9 S step @compose))))))))))
end DusartFinitePlain


