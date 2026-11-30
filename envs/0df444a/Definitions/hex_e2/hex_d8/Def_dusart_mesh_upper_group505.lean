-- Prove2me | Definitions.hex_e2.hex_d8.Def_dusart_mesh_upper_group505
-- name    : dusart_mesh_upper_group505
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:18.69746+00:00
-- url     : https://prove2.me/theorems/e2d88881-ed65-4e1f-8b5f-521e8cbc397c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_98.hex_13.Def_dusart_mesh_upper_group505_part00
import Definitions.hex_b6.hex_ec.Def_dusart_mesh_upper_group505_part01
import Definitions.hex_cd.hex_a8.Def_dusart_mesh_upper_group505_part02
import Definitions.hex_e2.hex_04.Def_dusart_mesh_upper_group505_part03
import Definitions.hex_20.hex_7f.Def_dusart_mesh_upper_group505_part04
import Definitions.hex_c7.hex_8a.Def_dusart_mesh_upper_group505_part05
import Definitions.hex_8b.hex_e0.Def_dusart_mesh_upper_group505_part06
import Definitions.hex_42.hex_85.Def_dusart_mesh_upper_group505_part07
import Definitions.hex_02.hex_33.Def_dusart_mesh_upper_group505_part08
import Definitions.hex_96.hex_fd.Def_dusart_mesh_upper_group505_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g505 : DusartNumeric.GenericSpec 6861218048 6877995264 6861154497758265 6877922532066369 := by
 intro S step compose
 exact (compose (g505_part0 S step @compose) (compose (g505_part1 S step @compose) (compose (g505_part2 S step @compose) (compose (g505_part3 S step @compose) (compose (g505_part4 S step @compose) (compose (g505_part5 S step @compose) (compose (g505_part6 S step @compose) (compose (g505_part7 S step @compose) (compose (g505_part8 S step @compose) (g505_part9 S step @compose))))))))))
end DusartFinitePlain


